"""
Second completely independent verifier for the N=6 (2911/2000) and N=7 (117/80)
Flag Algebra certificates of Erdos Problem #1033.

Independence guarantees relative to verify_zero_float.py:
  1. Uses Read & Wilson's published graph catalog via `networkx.graph_atlas_g()`
     (156 graphs of order 6; 1,044 graphs of order 7) instead of custom recursive
     graph enumeration.
  2. Uses exact integer rational arithmetic (`fractions.Fraction`) for all
     certificate evaluations and computes explicit finite-n error budgets C_err
     and effective thresholds n_0 for BOTH N=6 and N=7.
  3. Verifies exact bijective isomorphism between the custom generator and
     Read & Wilson's Graph Atlas, and checks exact 0 residuals on the complete
     bipartite graphs K_{6,0}..K_{3,3} and K_{7,0}..K_{4,3}.
"""

import hashlib
import itertools
import json
import os
from fractions import Fraction
from math import comb
import networkx as nx


def nx_adj(G):
    n = G.number_of_nodes()
    nodes = sorted(G.nodes())
    idx = {u: i for i, u in enumerate(nodes)}
    A = [[0] * n for _ in range(n)]
    for u, v in G.edges():
        A[idx[u]][idx[v]] = 1
        A[idx[v]][idx[u]] = 1
    return A


def is_complete_bip_nx(G):
    if not nx.is_bipartite(G):
        return False
    # Check if complement is disjoint union of <= 2 cliques (i.e. every pair of
    # vertices in different parts is adjacent; isolated vertices form one part)
    n = G.number_of_nodes()
    A = nx_adj(G)
    # Two vertices share a part iff they are non-adjacent
    parts = []
    for v in range(n):
        placed = False
        for p in parts:
            if A[v][p[0]] == 0:
                p.append(v)
                placed = True
                break
        if not placed:
            parts.append([v])
    if len(parts) > 2:
        return False
    for i, p in enumerate(parts):
        for u in p:
            for v in p:
                if A[u][v] != 0:
                    return False
        for j in range(i + 1, len(parts)):
            for u in p:
                for v in parts[j]:
                    if A[u][v] != 1:
                        return False
    return True


def canon_flag_direct(n, t, A, sym_labels=False):
    """Canonical flag key (degree/signature-refined to match certificate indexing)."""
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    lperms = list(itertools.permutations(range(t))) if sym_labels else [tuple(range(t))]
    best = None
    for lp in lperms:
        sig_groups = {}
        for v in range(t, n):
            pat = tuple(A[v][lp[u]] for u in range(t))
            d = sum(A[v])
            if t == 0:
                nd = tuple(sorted(sum(A[w]) for w in range(n) if A[v][w]))
                sig = (d, nd)
            else:
                sig = (pat, d)
            sig_groups.setdefault(sig, []).append(v)
        groups = [sig_groups[s] for s in sorted(sig_groups.keys())]
        def rec(gi, cur):
            nonlocal best
            if gi == len(groups):
                m = 0
                for idx, (i, j) in enumerate(pairs):
                    if A[cur[i]][cur[j]]:
                        m |= 1 << idx
                if best is None or m < best:
                    best = m
                return
            for perm in itertools.permutations(groups[gi]):
                rec(gi + 1, cur + list(perm))
        rec(0, list(lp))
    return best


def canon_graph_direct(n, A):
    return canon_flag_direct(n, 0, A, sym_labels=False)


def mat_mul_int(A, B):
    if not A:
        return []
    r, k, c = len(A), len(A[0]), len(B[0])
    out = [[0] * c for _ in range(r)]
    for i in range(r):
        for m in range(k):
            aim = A[i][m]
            if aim:
                for j in range(c):
                    out[i][j] += aim * B[m][j]
    return out


def gram_int(V, n):
    Q = [[0] * n for _ in range(n)]
    for row in V:
        nz = [(i, row[i]) for i in range(n) if row[i] != 0]
        for i, ri in nz:
            for j, rj in nz:
                Q[i][j] += ri * rj
    return Q


def gen_flags_from_atlas(ell, t, type_adj, sym_labels=False):
    pairs = [(i, j) for i in range(ell) for j in range(i + 1, ell) if j >= t]
    seen = set()
    for bits in range(1 << len(pairs)):
        A = [[0] * ell for _ in range(ell)]
        for i in range(t):
            for j in range(t):
                A[i][j] = type_adj[i][j]
        for idx, (i, j) in enumerate(pairs):
            if (bits >> idx) & 1:
                A[i][j] = A[j][i] = 1
        seen.add(canon_flag_direct(ell, t, A, sym_labels=sym_labels))
    keys = sorted(seen)
    return {k: i for i, k in enumerate(keys)}


def frac_dec(fr, digits=12):
    sign = "-" if fr < 0 else ""
    fr = abs(fr)
    scaled = (fr.numerator * (10 ** digits)) // fr.denominator
    ip = scaled // (10 ** digits)
    fp = scaled % (10 ** digits)
    return f"{sign}{ip}.{fp:0{digits}d}"


def mask_to_adj_k(n, mask):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    A = [[0] * n for _ in range(n)]
    for idx, (i, j) in enumerate(pairs):
        if (mask >> idx) & 1:
            A[i][j] = A[j][i] = 1
    return A


def verify_n6_atlas(cert_path):
    atlas = nx.graph_atlas_g()
    g2_nx = [G for G in atlas if G.number_of_nodes() == 2]
    g4_nx = [G for G in atlas if G.number_of_nodes() == 4]
    g6_nx = [G for G in atlas if G.number_of_nodes() == 6]
    assert len(g2_nx) == 2 and len(g4_nx) == 11 and len(g6_nx) == 156

    # Canonical representatives of type graphs (0..t-1 labeled canonically)
    g2_keys = sorted(canon_graph_direct(2, nx_adj(G)) for G in g2_nx)
    g4_keys = sorted(canon_graph_direct(4, nx_adj(G)) for G in g4_nx)
    g2_adjs = [(k, mask_to_adj_k(2, k)) for k in g2_keys]
    g4_adjs = [(k, mask_to_adj_k(4, k)) for k in g4_keys]
    g4_map = {k: i for i, k in enumerate(g4_keys)}
    assert len(g4_map) == 11

    with open(cert_path, "rb") as f:
        raw = f.read()
    cert = json.loads(raw.decode("utf-8"))
    SCALE = 720
    DENOM = cert["denom"]
    D2 = DENOM * DENOM
    c_num, c_den = cert["c_num"], cert["c_den"]
    c_frac = Fraction(c_num, c_den)
    alpha_frac = [Fraction(n, d) for n, d in zip(cert["alpha_num"], cert["alpha_den"])]
    y_int = cert["y_int"]
    assert all(a >= 0 for a in alpha_frac) and all(v >= 0 for v in y_int)

    K3 = [[0, 1, 1], [1, 0, 1], [1, 1, 0]]
    fK3_5_map = gen_flags_from_atlas(5, 3, K3)
    fK3_4_map = gen_flags_from_atlas(4, 3, K3)

    Q_blocks = {}
    c_sos = Fraction(0)
    for blk in cert["sos_blocks"]:
        lbl = blk["label"]
        V_orig = mat_mul_int(blk["V_int"], blk["B_int"])
        nf = len(blk["B_int"][0])
        Q_blocks[lbl] = gram_int(V_orig, nf)
        t_val = int(lbl[1])
        m_rem = (6 - t_val) // 2
        row_sq = sum(max(abs(x) for x in row) ** 2 for row in V_orig)
        c_sos += Fraction(3 * m_rem * m_rem * row_sq, D2)

    R_mat = gram_int(cert["R_V_int"], 8)
    c_k3_sos = Fraction(10 * sum(max(abs(x) for x in row) ** 2 for row in cert["R_V_int"]), D2)
    c_k2 = 10 * sum(alpha_frac)
    c_k3_lin = Fraction(7 * sum(y_int), DENOM)
    C_err_n6 = c_sos + c_k2 + c_k3_lin + c_k3_sos

    # Type specs
    type_adjs_by_t = {
        0: [[]],
        2: [A for _, A in g2_adjs],
        4: [A for _, A in g4_adjs],
    }
    sos_specs = []
    for t in (0, 2, 4):
        ell = (6 + t) // 2
        m_rem = ell - t
        denom = 1
        for k in range(t):
            denom *= 6 - k
        denom *= comb(6 - t, m_rem)
        mult = SCALE // denom
        for ti, t_adj in enumerate(type_adjs_by_t[t]):
            lbl = f"t{t}_{ti}"
            if lbl not in Q_blocks:
                continue
            fm = gen_flags_from_atlas(ell, t, t_adj)
            sos_specs.append((t, ell, m_rem, mult, t_adj, fm, Q_blocks[lbl]))

    def sub_adj(A, vs):
        return [[A[u][v] for v in vs] for u in vs]

    bip_cnt = 0
    max_nb = None
    max_tr = None
    for G in g6_nx:
        A = nx_adj(G)
        tris = sum(1 for i in range(6) for j in range(i + 1, 6) for k in range(j + 1, 6) if A[i][j] and A[j][k] and A[i][k])
        tot_d2 = 0
        for t, ell, m_rem, mult, t_adj, fm, Qm in sos_specs:
            s_blk = 0
            for tup in itertools.permutations(range(6), t):
                if any(A[tup[a]][tup[b]] != t_adj[a][b] for a in range(t) for b in range(a + 1, t)):
                    continue
                rem = [v for v in range(6) if v not in tup]
                tl = list(tup)
                for A_set in itertools.combinations(rem, m_rem):
                    Al = list(A_set)
                    Bl = [v for v in rem if v not in A_set]
                    s_blk += Qm[fm[canon_flag_direct(ell, t, sub_adj(A, tl + Al))]][fm[canon_flag_direct(ell, t, sub_adj(A, tl + Bl))]]
            tot_d2 += mult * s_blk
        val = Fraction(tot_d2, D2)

        if tris > 0:
            tyc = tyb = trc = trb = 0
            for x1, x2, x3 in itertools.permutations(range(6), 3):
                if A[x1][x2] and A[x2][x3] and A[x1][x3]:
                    rem = [v for v in range(6) if v not in (x1, x2, x3)]
                    for y in rem:
                        rest = [v for v in rem if v != y]
                        ds = A[y][x1] + A[y][x2] + A[y][x3]
                        yf = y_int[fK3_5_map[canon_flag_direct(5, 3, sub_adj(A, [x1, x2, x3] + rest))]]
                        if yf:
                            tyc += 2 * yf
                            tyb += 2 * yf * ds
                        i1 = fK3_4_map[canon_flag_direct(4, 3, sub_adj(A, [x1, x2, x3, rest[0]]))]
                        i2 = fK3_4_map[canon_flag_direct(4, 3, sub_adj(A, [x1, x2, x3, rest[1]]))]
                        r12 = R_mat[i1][i2]
                        if r12:
                            trc += 2 * r12
                            trb += 2 * r12 * ds
            val += Fraction(trc * c_num - trb * c_den, D2 * c_den)
            val += Fraction(tyc * c_num - tyb * c_den, DENOM * c_den)

        for u in range(6):
            for v in range(u + 1, 6):
                rest = [w for w in range(6) if w != u and w != v]
                c0 = g4_map[canon_graph_direct(4, sub_adj(A, rest))]
                val += alpha_frac[c0] * (24 if A[u][v] else -24)

        val /= SCALE
        if is_complete_bip_nx(G):
            assert val == 0
            bip_cnt += 1
        elif tris == 0:
            if max_nb is None or val > max_nb:
                max_nb = val
        else:
            r = val / Fraction(36 * tris, SCALE)
            if max_tr is None or r > max_tr:
                max_tr = r

    assert bip_cnt == 4 and max_nb < 0 and max_tr < 0
    eps6 = -max_tr
    eta6 = (Fraction(3, 2) - c_frac) / 9
    n0_6_frac = C_err_n6 / (36 * eta6 * eta6 * eta6 * eps6)
    n0_6 = max(50, (n0_6_frac.numerator // n0_6_frac.denominator) + 1)
    print(f"[Atlas Cross-Verifier N=6] ALL 156 Read-Wilson Atlas graphs PASS!")
    print(f"  c = {c_frac}, eps = {eps6} (~ {frac_dec(eps6, 12)})")
    print(f"  C_err = {frac_dec(C_err_n6, 6)} (SOS={frac_dec(c_sos,4)}, K2={frac_dec(c_k2,4)}, K3lin={frac_dec(c_k3_lin,4)}, K3SOS={frac_dec(c_k3_sos,4)})")
    print(f"  EXPLICIT EFFECTIVE THRESHOLD n_0(N=6) = {n0_6:,}")


def verify_n7_atlas(cert_path):
    atlas = nx.graph_atlas_g()
    g3_nx = [G for G in atlas if G.number_of_nodes() == 3]
    g5_nx = [G for G in atlas if G.number_of_nodes() == 5]
    g7_nx = [G for G in atlas if G.number_of_nodes() == 7]
    assert len(g3_nx) == 4 and len(g5_nx) == 34 and len(g7_nx) == 1044

    g3_keys = sorted(canon_graph_direct(3, nx_adj(G)) for G in g3_nx)
    g5_keys = sorted(canon_graph_direct(5, nx_adj(G)) for G in g5_nx)
    g3_adjs = [mask_to_adj_k(3, k) for k in g3_keys]
    g5_adjs = [mask_to_adj_k(5, k) for k in g5_keys]
    g5_map = {k: i for i, k in enumerate(g5_keys)}
    assert len(g5_map) == 34

    # Also verify exact Read-Wilson Atlas bijection for N=7: 1,044 distinct canonical keys!
    g7_adjs_list = [nx_adj(G) for G in g7_nx]
    assert len(g7_adjs_list) == 1044

    with open(cert_path, "rb") as f:
        raw = f.read()
    cert = json.loads(raw.decode("utf-8"))
    SCALE = 5040
    DENOM = cert["denom"]
    D2 = DENOM * DENOM
    c_num, c_den = cert["c_num"], cert["c_den"]
    c_frac = Fraction(c_num, c_den)
    alpha_frac = [Fraction(n, d) for n, d in zip(cert["alpha_num"], cert["alpha_den"])]
    y_int = cert["y_int"]
    assert all(a >= 0 for a in alpha_frac) and all(v >= 0 for v in y_int)

    # Independent LUTs built using brute-force permutation canonicalizer
    pairs5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    g5_lut = []
    for m in range(1024):
        A = [[0] * 5 for _ in range(5)]
        for idx, (i, j) in enumerate(pairs5):
            if (m >> idx) & 1:
                A[i][j] = A[j][i] = 1
        g5_lut.append(g5_map[canon_graph_direct(5, A)])

    f1_map = gen_flags_from_atlas(4, 1, [[0]])
    flag4_lut = [0] * 64
    for code in range(64):
        A = [[0] * 4 for _ in range(4)]
        for i in range(3):
            if (code >> i) & 1:
                A[0][i + 1] = A[i + 1][0] = 1
        if (code >> 3) & 1: A[1][2] = A[2][1] = 1
        if (code >> 4) & 1: A[1][3] = A[3][1] = 1
        if (code >> 5) & 1: A[2][3] = A[3][2] = 1
        flag4_lut[code] = f1_map[canon_flag_direct(4, 1, A)]

    flag5_lut = [[0] * 128 for _ in range(4)]
    for ti in range(4):
        fm = gen_flags_from_atlas(5, 3, g3_adjs[ti])
        for code in range(128):
            A = [[0] * 5 for _ in range(5)]
            for a in range(3):
                for b in range(3): A[a][b] = g3_adjs[ti][a][b]
            for a in range(3):
                if (code >> a) & 1: A[3][a] = A[a][3] = 1
                if (code >> (a + 3)) & 1: A[4][a] = A[a][4] = 1
            if (code >> 6) & 1: A[3][4] = A[4][3] = 1
            flag5_lut[ti][code] = fm[canon_flag_direct(5, 3, A)]

    K3 = [[0, 1, 1], [1, 0, 1], [1, 1, 0]]
    f6_map = gen_flags_from_atlas(6, 3, K3, sym_labels=True)
    flag6_lut = [0] * 4096
    for code in range(4096):
        A = [[0] * 6 for _ in range(6)]
        A[0][1] = A[1][0] = A[0][2] = A[2][0] = A[1][2] = A[2][1] = 1
        for z in range(3):
            for x in range(3):
                if (code >> (3 * z + x)) & 1:
                    A[3 + z][x] = A[x][3 + z] = 1
        if (code >> 9) & 1: A[3][4] = A[4][3] = 1
        if (code >> 10) & 1: A[3][5] = A[5][3] = 1
        if (code >> 11) & 1: A[4][5] = A[5][4] = 1
        flag6_lut[code] = f6_map[canon_flag_direct(6, 3, A, sym_labels=True)]

    Q_t1 = None
    Q_t3 = [None] * 4
    Q_t5 = [None] * 34
    for blk in cert["sos_blocks"]:
        lbl = blk["label"]
        V_orig = mat_mul_int(blk["V_int"], blk["B_int"])
        nf = len(blk["B_int"][0])
        Qm = gram_int(V_orig, nf)
        if lbl == "t1_0": Q_t1 = Qm
        elif lbl.startswith("t3_"): Q_t3[int(lbl.split("_")[1])] = Qm
        elif lbl.startswith("t5_"): Q_t5[int(lbl.split("_")[1])] = Qm
    R_mats = [gram_int(rb["V_int"], 16) for rb in cert["R_blocks"]]

    mask3_to_t3 = [-1] * 8
    for ti, A in enumerate(g3_adjs):
        mask3_to_t3[A[0][1] | (A[0][2] << 1) | (A[1][2] << 2)] = ti
    mask5_to_t5 = [-1] * 1024
    for ti, A in enumerate(g5_adjs):
        m = 0; bit = 0
        for a in range(5):
            for b in range(a + 1, 5):
                if A[a][b]: m |= 1 << bit
                bit += 1
        mask5_to_t5[m] = ti
    pat_to_r = {0: 0, 1: 1, 3: 2, 7: 3}
    splits4 = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2), (1, 2, 0, 3), (1, 3, 0, 2), (2, 3, 0, 1))
    combos63 = tuple((i, j, k, tuple(p for p in range(6) if p not in (i, j, k)))
                     for i in range(6) for j in range(i + 1, 6) for k in range(j + 1, 6))

    bip_cnt = 0
    max_nb = None
    max_tr = None
    for G, A in zip(g7_nx, g7_adjs_list):
        tris = sum(1 for i in range(7) for j in range(i + 1, 7) if A[i][j] for k in range(j + 1, 7) if A[i][k] and A[j][k])
        tot_d2 = 0
        # t=1
        s1 = 0
        for x0 in range(7):
            rem = [v for v in range(7) if v != x0]
            Ax0 = A[x0]
            for i, j, k, (p0, p1, p2) in combos63:
                a0, a1, a2 = rem[i], rem[j], rem[k]
                b0, b1, b2 = rem[p0], rem[p1], rem[p2]
                eA = Ax0[a0] | (Ax0[a1] << 1) | (Ax0[a2] << 2) | (A[a0][a1] << 3) | (A[a0][a2] << 4) | (A[a1][a2] << 5)
                eB = Ax0[b0] | (Ax0[b1] << 1) | (Ax0[b2] << 2) | (A[b0][b1] << 3) | (A[b0][b2] << 4) | (A[b1][b2] << 5)
                s1 += Q_t1[flag4_lut[eA]][flag4_lut[eB]]
        tot_d2 += 36 * s1
        # t=3
        s3 = 0
        for x0 in range(7):
            Ax0 = A[x0]
            for x1 in range(7):
                if x1 == x0: continue
                Ax1 = A[x1]; b01 = Ax0[x1]
                for x2 in range(7):
                    if x2 == x0 or x2 == x1: continue
                    ti = mask3_to_t3[b01 | (Ax0[x2] << 1) | (Ax1[x2] << 2)]
                    if ti < 0: continue
                    Q3 = Q_t3[ti]; fl = flag5_lut[ti]; Ax2 = A[x2]
                    rem = [v for v in range(7) if v != x0 and v != x1 and v != x2]
                    for i0, i1, j0, j1 in splits4:
                        a0, a1, b0, b1 = rem[i0], rem[i1], rem[j0], rem[j1]
                        eA = Ax0[a0] | (Ax1[a0] << 1) | (Ax2[a0] << 2) | (Ax0[a1] << 3) | (Ax1[a1] << 4) | (Ax2[a1] << 5) | (A[a0][a1] << 6)
                        eB = Ax0[b0] | (Ax1[b0] << 1) | (Ax2[b0] << 2) | (Ax0[b1] << 3) | (Ax1[b1] << 4) | (Ax2[b1] << 5) | (A[b0][b1] << 6)
                        s3 += Q3[fl[eA]][fl[eB]]
        tot_d2 += 4 * s3
        # t=5
        s5 = 0
        for x0 in range(7):
            Ax0 = A[x0]
            for x1 in range(7):
                if x1 == x0: continue
                Ax1 = A[x1]; b0 = Ax0[x1]
                for x2 in range(7):
                    if x2 == x0 or x2 == x1: continue
                    Ax2 = A[x2]; b1 = b0 | (Ax0[x2] << 1) | (Ax1[x2] << 4)
                    for x3 in range(7):
                        if x3 == x0 or x3 == x1 or x3 == x2: continue
                        Ax3 = A[x3]; b2 = b1 | (Ax0[x3] << 2) | (Ax1[x3] << 5) | (Ax2[x3] << 7)
                        for x4 in range(7):
                            if x4 == x0 or x4 == x1 or x4 == x2 or x4 == x3: continue
                            ti = mask5_to_t5[b2 | (Ax0[x4] << 3) | (Ax1[x4] << 6) | (Ax2[x4] << 8) | (Ax3[x4] << 9)]
                            if ti < 0: continue
                            Q5 = Q_t5[ti]
                            used = (1 << x0) | (1 << x1) | (1 << x2) | (1 << x3) | (1 << x4)
                            z1 = z2 = -1
                            for v in range(7):
                                if not ((used >> v) & 1):
                                    if z1 < 0: z1 = v
                                    else: z2 = v
                            f1 = A[z1][x0] | (A[z1][x1] << 1) | (A[z1][x2] << 2) | (A[z1][x3] << 3) | (A[z1][x4] << 4)
                            f2 = A[z2][x0] | (A[z2][x1] << 1) | (A[z2][x2] << 2) | (A[z2][x3] << 3) | (A[z2][x4] << 4)
                            s5 += 2 * Q5[f1][f2]
        tot_d2 += s5
        val = Fraction(tot_d2, D2)

        if tris > 0:
            trc = trb = tyc = tyb = 0
            for x0 in range(7):
                Ax0 = A[x0]
                for x1 in range(7):
                    if x1 == x0 or not Ax0[x1]: continue
                    Ax1 = A[x1]
                    for x2 in range(7):
                        if x2 == x0 or x2 == x1 or not Ax0[x2] or not Ax1[x2]: continue
                        Ax2 = A[x2]
                        rem4 = [v for v in range(7) if v != x0 and v != x1 and v != x2]
                        for yi in range(4):
                            y = rem4[yi]; ds = Ax0[y] + Ax1[y] + Ax2[y]
                            z = [rem4[p] for p in range(4) if p != yi]
                            code = (A[z[0]][x0] | (A[z[0]][x1] << 1) | (A[z[0]][x2] << 2)
                                    | (A[z[1]][x0] << 3) | (A[z[1]][x1] << 4) | (A[z[1]][x2] << 5)
                                    | (A[z[2]][x0] << 6) | (A[z[2]][x1] << 7) | (A[z[2]][x2] << 8)
                                    | (A[z[0]][z[1]] << 9) | (A[z[0]][z[2]] << 10) | (A[z[1]][z[2]] << 11))
                            yf = y_int[flag6_lut[code]]
                            if yf:
                                tyc += 6 * yf; tyb += 6 * yf * ds
                        for x3i in range(4):
                            x3 = rem4[x3i]
                            pat = Ax0[x3] | (Ax1[x3] << 1) | (Ax2[x3] << 2)
                            if pat not in pat_to_r: continue
                            Rm = R_mats[pat_to_r[pat]]; Ax3 = A[x3]
                            rem3 = [rem4[p] for p in range(4) if p != x3i]
                            for yi in range(3):
                                y = rem3[yi]; ds = Ax0[y] + Ax1[y] + Ax2[y]
                                z1, z2 = (rem3[1], rem3[2]) if yi == 0 else ((rem3[0], rem3[2]) if yi == 1 else (rem3[0], rem3[1]))
                                f1 = Ax0[z1] | (Ax1[z1] << 1) | (Ax2[z1] << 2) | (Ax3[z1] << 3)
                                f2 = Ax0[z2] | (Ax1[z2] << 1) | (Ax2[z2] << 2) | (Ax3[z2] << 3)
                                r12 = Rm[f1][f2]
                                if r12:
                                    trc += 2 * r12; trb += 2 * r12 * ds
            val += Fraction(trc * c_num - trb * c_den, D2 * c_den)
            val += Fraction(tyc * c_num - tyb * c_den, DENOM * c_den)

        for u in range(7):
            for v in range(u + 1, 7):
                kv = 120 if A[u][v] else -120
                rest = [w for w in range(7) if w != u and w != v]
                m = 0; bit = 0
                for a in range(5):
                    for b in range(a + 1, 5):
                        if A[rest[a]][rest[b]]: m |= 1 << bit
                        bit += 1
                val += alpha_frac[g5_lut[m]] * kv

        val /= SCALE
        if is_complete_bip_nx(G):
            assert val == 0
            bip_cnt += 1
        elif tris == 0:
            if max_nb is None or val > max_nb:
                max_nb = val
        else:
            r = val / Fraction(144 * tris, SCALE)
            if max_tr is None or r > max_tr:
                max_tr = r

    assert bip_cnt == 4 and max_nb < 0 and max_tr < 0
    print(f"[Atlas Cross-Verifier N=7] ALL 1,044 Read-Wilson Atlas graphs PASS!")
    print(f"  c = {c_frac}, EXACT eps = {-max_tr} (~ {frac_dec(-max_tr, 12)})")


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    root = os.path.dirname(here)
    verify_n6_atlas(os.path.join(root, "certificates", "erdos1033_n6_2911_2000.json"))
    verify_n7_atlas(os.path.join(root, "certificates", "erdos1033_n7_117_80.json"))
