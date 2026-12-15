def signature(n, edges):
    adj = [[] for _ in range(n)]
    for a,b in edges:
        adj[a].append(b)
        adj[b].append(a)
    def rooted(v, parent):
        return '(' + ''.join(sorted(rooted(w,v) for w in adj[v] if w != parent)) + ')'
    return min(rooted(v,-1) for v in range(n))

def trees_up_to(bound):
    current = [()]
    yield 1,current
    for n in range(2,bound+1):
        unique = {}
        for edges in current:
            for parent in range(n-1):
                new = edges + ((parent,n-1),)
                unique.setdefault(signature(n,new),new)
        current = list(unique.values())
        yield n,current
def det(array, p):
    b = [[x % p for x in row] for row in array]
    n = len(b)
    value = 1
    for i in range(n):
        if not b[i][i]:
            for j in range(i + 1, n):
                if b[j][i]:
                    b[j], b[i] = b[i], b[j]
                    value = -value
                    break
            else:
                return 0
        value = value * b[i][i] % p
        inv = pow(b[i][i], -1, p)
        for j in range(i + 1, n):
            if b[j][i]:
                q = b[j][i] * inv % p
                for a in range(i + 1, n):
                    b[j][a] = (b[j][a] - q * b[i][a]) % p
    return value

def prod(a, p):
    z = 1
    for x in a:
        z = z * x % p
    return z

def transformed(m):
    n = len(m)
    return {
        (i, j): [
            sum(a[k] * b[k + d] - a[k + d] * b[k] for k in range(n - d))
            for d in range(1, n)
        ]
        for i, a in enumerate(m)
        for j, b in enumerate(m)
    }

def incidence(n, edges):
    return [[int(j == t) - int(i == t) for t in range(1, n)] for i, j in edges]
