"""Audit source nodes, Lean names, completion flags, labels, and generated graph."""
from pathlib import Path
import collections
import json
import re
import pygraphviz

ROOT = Path(__file__).resolve().parent.parent
BP = ROOT / 'blueprint'
source = (BP / 'src/content.tex').read_text()
metadata = json.loads((BP / 'node-inventory.json').read_text())
node_pattern = re.compile(r'\\begin\{(definition|assumption|lemma|proposition|corollary|theorem)\}(.*?)\\end\{\1\}', re.S)
proof_pattern = re.compile(r'\\begin\{proof\}(.*?)\\end\{proof\}', re.S)
nodes = {}
for kind, body in node_pattern.findall(source):
    labels = re.findall(r'\\label\{([^}]+)\}', body)
    names = re.findall(r'\\lean\{([^}]+)\}', body)
    assert len(labels) == len(names) == 1, (kind, labels, names)
    label, name = labels[0], names[0]
    assert label not in nodes, f'Duplicate label: {label}'
    assert name.startswith('GLChallenge.'), name
    nodes[label] = (kind, name, body)
assert len(nodes) == len(metadata)
for n in metadata:
    kind, name, body = nodes[n['label']]
    assert (kind, name) == (n['kind'], n['lean'])
    assert (r'\leanok' in body) == n['existing']
    assert (r'\notready' in body) == n['notready']
    actual = [v.strip() for group in re.findall(r'\\uses\{([^}]+)\}', body) for v in group.split(',')]
    assert actual == n['statement_dependencies'], n['label']
for proof in proof_pattern.findall(source):
    assert r'\leanok' not in proof and r'\mathlibok' not in proof
all_uses = [v.strip() for group in re.findall(r'\\uses\{([^}]+)\}', source) for v in group.split(',')]
assert set(all_uses) <= nodes.keys(), set(all_uses) - nodes.keys()
for n in metadata:
    start = source.index(r'\label{' + n['label'] + '}')
    end = source.index(r'\end{' + n['kind'] + '}', start) + len(r'\end{' + n['kind'] + '}')
    following = source[end:]
    proof = re.match(r'\s*\\begin\{proof\}(.*?)\\end\{proof\}', following, re.S)
    actual = [] if proof is None else [v.strip() for group in re.findall(r'\\uses\{([^}]+)\}', proof[1]) for v in group.split(',')]
    assert actual == n['proof_dependencies'], (n['label'], actual, n['proof_dependencies'])
# All Challenge declarations should be mapped; proposed names intentionally do not exist.
lean = (ROOT / 'Challenge.lean').read_text()
existing = {'GLChallenge.' + n for n in re.findall(r'^(?:noncomputable )?(?:def|structure|theorem)\s+(\w+)', lean, re.M)}
linked = {n[1] for n in nodes.values()}
assert existing <= linked, existing - linked
# Check the source dependency graph is acyclic and assumptions reach both targets.
adjacency = collections.defaultdict(set)
for n in metadata:
    for dep in n['statement_dependencies'] + n['proof_dependencies']:
        adjacency[dep].add(n['label'])
def reachable(start):
    seen, pending = set(), list(adjacency[start])
    while pending:
        v = pending.pop()
        if v not in seen:
            seen.add(v); pending.extend(adjacency[v])
    return seen
for v in nodes:
    assert v not in reachable(v), f'Cycle through {v}'
assumptions = ['assump:Assumption-' + s for s in ('P', 'A1', 'A2', 'A3', 'A4')]
targets = ['thm:A', 'thm:B']
for a in assumptions:
    assert nodes[a][0] == 'assumption'
    assert set(targets) <= reachable(a)
html = (BP / 'web/dep_graph_document.html').read_text()
match = re.search(r'\.renderDot\(`(.*?)`\)', html, re.S)
assert match, 'No generated DOT graph'
graph = pygraphviz.AGraph(string=match[1])
assert set(map(str, graph.nodes())) == set(nodes)
for label in assumptions + targets:
    assert graph.has_node(label)
    assert f'id="{label}_modal"' in html
for label in assumptions:
    assert 'Assumption' in graph.get_node(label).attr['label']
for label in targets:
    attrs = graph.get_node(label).attr
    assert not attrs.get('fillcolor'), f'Target incorrectly marked proved: {label}'
    assert nodes[label][1] in html
pdf_log = (BP / 'print/print.log').read_text()
assert not re.search(r'undefined|Overfull|^!', pdf_log, re.M)
report = {
    'nodes': len(nodes), 'by_kind': dict(collections.Counter(v[0] for v in nodes.values())),
    'chapters': dict(collections.Counter(n['chapter'] for n in metadata)),
    'existing_lean_declarations': len(existing), 'proposed_lean_declarations': len(linked-existing),
    'not_ready_nodes': [n['label'] for n in metadata if n['notready']],
    'source_direct_dependency_edges': sum(len(n['statement_dependencies'])+len(n['proof_dependencies']) for n in metadata),
    'rendered_graph_nodes': graph.number_of_nodes(), 'rendered_graph_edges': graph.number_of_edges(),
    'assumptions_verified': assumptions, 'targets_verified': targets,
    'unresolved_labels': [], 'proofs_marked_complete': 0,
}
(BP / 'validation.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps(report, indent=2))
