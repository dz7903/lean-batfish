import re, sys, os, itertools
d = sys.argv[1]; K = int(sys.argv[2]); H = K//2
cfgs = {}
for f in os.listdir(d):
    if not f.endswith('.cfg'): continue
    txt = open(os.path.join(d,f)).read()
    host = re.search(r'^hostname (\S+)', txt, re.M).group(1)
    clists = {}
    for m in re.finditer(r'^ip community-list standard (\S+) permit (\S+)', txt, re.M):
        clists.setdefault(m.group(1), set()).add(m.group(2))
    rmaps = {}
    cur = None
    for line in txt.splitlines():
        m = re.match(r'route-map (\S+) (permit|deny) (\d+)', line)
        if m:
            cur = {'act': m.group(2), 'match': [], 'set': []}
            rmaps.setdefault(m.group(1), []).append(cur); continue
        if cur is not None and line.startswith(' match community '):
            cur['match'].append(('comm', line.split()[2]))
        elif cur is not None and line.startswith(' match'):
            cur['match'].append(('other', line))
        elif cur is not None and line.startswith(' set community'):
            cur['set'] += [x for x in line.split()[2:] if ':' in x]
        elif not line.startswith(' '): cur = None
    nbr = {}
    for m in re.finditer(r'^ neighbor (\S+) description (\S+)', txt, re.M): nbr[m.group(1)] = m.group(2)
    inm, outm = {}, {}
    for m in re.finditer(r'^ neighbor (\S+) route-map (\S+) (in|out)', txt, re.M):
        (inm if m.group(3)=='in' else outm)[nbr[m.group(1)]] = m.group(2)
    cfgs[host] = (clists, rmaps, inm, outm)
def run(host, rm, comms):
    clists, rmaps, _, _ = cfgs[host]
    if rm is None: return True, comms
    for c in rmaps[rm]:
        ok = True
        for k, v in c['match']:
            if k == 'other': ok = False  # prefix lists: p external, not matched by FABRIC
            elif not (clists.get(v, set()) & comms): ok = False
        if ok:
            if c['act'] == 'deny': return False, comms
            return True, comms | set(c['set'])
    return False, comms
def passes(u, v, comms):
    ok, c = run(u, cfgs[u][3].get(v), comms)
    if not ok: return False
    ok, c = run(v, cfgs[v][2].get(u), c)
    return ok
base = {'65003:1'}
def tt(t): return '65100:%d' % t
Ss = [[t] for t in range(1,9)] + [list(c) for c in itertools.combinations(range(1,9),2)]
worst = 99
for S in Ss:
    comms = base | {tt(t) for t in S}
    for p in range(K):
        for x in range(H):
            e = 'edge%d_%d' % (p, x)
            groups = 0
            for i in range(H):
                a = 'aggr%d_%d' % (p, i)
                if not passes(a, e, comms | {'65000:1','65010:0'}): continue
                n = sum(1 for j in range(H) if passes('core%d' % (i*H+j), a, comms))
                if n > 0: groups += 1
            if groups < worst or groups <= 3:
                if groups <= 3: print('S', S, e, groups)
                worst = min(worst, groups)
print('worst', worst)
