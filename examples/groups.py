"""Section 7, a finite illustration. Python 3.10+, no external packages.

Each clique vertex has neighbors in just one independent triple. An
independent set can use at most one clique vertex. A tree uses at most
two, and all its other vertices must be their neighbors. These two
observations reduce the checks to a quadratic number of cases.
"""
from itertools import combinations

def require(value):
    if not value:
        raise ValueError("invalid certificate")

def instance(p, extra=0):
    require(p >= 4 and extra >= 0)
    k = 3*p - 5
    groups = [[("U",i,j) for j in range(k + (extra if i == p-1 else 0))] for i in range(p)]
    triples = [[("X",i,j) for j in range(3)] for i in range(p)]
    U = set().union(*groups)
    X = set().union(*triples)
    V = U | X
    adj = {u: U - {u} for u in U}
    for group, triple in zip(groups, triples):
        for x in triple:
            adj[x] = set(group)
            for u in group:
                adj[u].add(x)
    require(all(v not in adj[v] and all(v in adj[u] for u in adj[v]) for v in V))
    require(all(U - {u} <= adj[u] for u in U))
    require(all(adj[x] <= U for x in X))

    # Fewer than k deletions leave the clique and at least one neighbor
    # for every surviving independent point. A minimum neighborhood cuts.
    require(len(U)>k and min(len(adj[x]) for x in X)==k)
    cut = adj[triples[0][0]]
    require(len(cut)==k and len(V-cut)>1 and not (adj[triples[0][0]]-cut))
    maximal = [X]+[{u} | (X-adj[u]) for u in U]
    largest = max(map(len,maximal))
    core = set().union(*(s for s in maximal if len(s)>=k+4))
    require(largest==k+5 and core==X)
    # For two clique vertices, only exclusive neighbors can be leaves.
    trees = [1+len(X & adj[u]) for u in U]
    trees.extend(2+len(X & (adj[u]^adj[v])) for u,v in combinations(U,2))
    require(max(trees)==8 and 8<=k+2)
    path = []
    for group,triple in zip(groups,triples):
        for j,x in enumerate(triple):
            path.extend((group[j],x))
        path.append(group[3])
    require(X<=set(path) and len(path)==7*p)
    full = path + sorted(U-set(path))
    require(len(full)==len(V) and set(full)==V)
    require(all(v in adj[u] for u,v in zip(full,full[1:])))
    print(f'p={p}  k={k}  vertices={len(V)}  alpha={largest}  largest tree={max(trees)}'
          f'  core={len(core)}  covering path={len(path)}  spanning path={len(full)}')

if __name__=='__main__':
    for params in [(4,0),(4,60),(5,0),(6,9)]:
        instance(*params)
