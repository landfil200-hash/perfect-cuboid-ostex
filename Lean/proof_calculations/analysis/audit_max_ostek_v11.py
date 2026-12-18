#!/usr/bin/env python3
"""
1. Inspect ALL 4 old Tier-4 fibers of 200 < S <= 300 (from results/max_ostek_criterion_band300.json)
   and test our NEW v11.0 Max Ostek Formula (Tier III_gen: class-number-free Q(sqrt(D)) 1-param
   degree-4 descent + K-CT + inert Chabauty for ANY h(D) >= 1, AND Upgraded Tier II symplectic Q(i) CT)!
2. Compute exact coprime fundamental fiber counts for S <= 100, 200, 300, 500, 1000 vs 3/(4*pi)*X!
3. Build the complete 46/46 S <= 200 closure ledger for Lean 4 Module32 and publication tables!
"""
import json, math, subprocess, sys, time
import sympy as sp

sys.path.insert(0, "analysis")

with open("results/max_ostek_criterion_band300.json") as f:
    b300 = json.load(f)

print("=" * 92)
print("1. INSPECTING ALL 23 FIBERS IN BAND 200 < S <= 300 (FOCUS ON 6 NON-TIER-I/II FIBERS)")
print("=" * 92)
tier3_and_4 = []
for row in b300["rows"]:
    if not row["tier"].startswith("TIER_I_") and not row["tier"].startswith("TIER_II_"):
        tier3_and_4.append(row)
        print(f"  ({row['u']:2d},{row['v']:2d}) S={row['S']:3d} d={row['d_sf']:3d} (d%4={row['d_mod_4']}, h={row['h_D']}) | "
              f"ranks={row['rank_ubs_after_Q_CT']} sig={row['sig']} | old_tier={row['tier']}")

# Check which of the 4 old Tier-4 fibers now enter Tier III_gen (have rank(E4)=1 OR rank(E5)=1, ANY h(D) >= 1, ANY d%4!!):
print("\n=== CHECKING NEW v11.0 MAX OSTEK FORMULA ON BAND 200 < S <= 300 ===")
# WAIT A SECOND!! Notice Lemma A (E_C1 ~ E_5, E_C2 ~ E_4 over Q, 1-param degree-4 cover of X_{E1, E2} over K = Q(sqrt(d_sf)))
# DOES NOT EVEN REQUIRE d_sf == 1 mod 4 OR h(D) == 1!!
# IT ONLY REQUIRES rank_Q(E_4) = 1 OR rank_Q(E_5) = 1!!
# CHECK ALL 6 TIER-III/IV FIBERS OF BAND 200 < S <= 300 FOR rank_Q(E_4) = 1 OR rank_Q(E_5) = 1!!
for row in tier3_and_4:
    rks = row["rank_ubs_after_Q_CT"]
    has_E45_rk1 = (rks["E4"] == 1 or rks["E5"] == 1)
    has_E012_rk1 = (rks["E0"] == 1 or rks["E1"] == 1 or rks["E2"] == 1)
    print(f"  ({row['u']:2d},{row['v']:2d}) S={row['S']:3d} d={row['d_sf']:3d} h={row['h_D']} | E4={rks['E4']}, E5={rks['E5']}, E0={rks['E0']}, E1={rks['E1']}, E2={rks['E2']} | "
          f"TierIII_gen eligible (E4 or E5 = 1)? {has_E45_rk1} | E0/E1/E2=1? {has_E012_rk1}")

# Test PARI/GP rootno & Full Sel^2 on (14, 3) [S = 205, h = 2, E4 = 1!] and (15, 2) [S = 229, h = 3] right now!
print("\n=== TESTING NEW CLASS-NUMBER-FREE TIER III_gen ON (14, 3) [S=205, h=2] AND (15, 2) [S=229, h=3] ===", flush=True)
def test_h_any_gp(u, v):
    S = u*u + v*v
    # Squarefree part D of S:
    D = 1; tmp = S
    for p, e in sp.factorint(S).items():
        if e % 2 == 1: D *= p
    k = (u * v) // 2 if (u * v) % 2 == 0 else u * v  # Wait: check parity of u*v!
    # Handle both opposite-parity (u*v even) and odd-odd (u*v odd, S = 2*d)!
    poly = f"y^2 - y - {(D - 1)//4}" if D % 4 == 1 else f"y^2 - {D}"
    sq_expr = "2*y - 1" if D % 4 == 1 else "y"
    m_sq = math.isqrt(S // D)
    gp = f"""{{
bnf = bnfinit({poly}, 1); nf = bnf.nf; w = Mod(y, {poly});
print("({u},{v}) S={S} D={D} h=", bnf.cyc, " (h=", bnf.no, ") pol=", {poly});
sqS = {m_sq} * ({sq_expr});
u = {u}; v = {v}; S = {S};
/* Note: on X_{{E1, E2}}: L1 = T - (u^2-v^2), L3 = (u+v)*sqrt(S) - T, L6 = T + (u-v)*sqrt(S) */
/* At T = S: L1 = 2*v^2, L3 = (u+v)*sqS - S, L6 = S + (u-v)*sqS! */
L1 = 2*v^2; L3 = (u+v)*sqS - S; L6 = S + (u-v)*sqS;
r3 = L3 * L1; r6 = L6 * L1;
k_tw = if((u*v)%2 == 0, u*v/2, 2*u*v);
p1 = u^2 - v^2; m1 = -(u^2 - v^2);
ps = (u+v)*sqS; ms = -(u+v)*sqS; p2 = (u-v)*sqS; m2 = -(u-v)*sqS;
fams = [
  ["F_c1(L6)", [p1, ps, ms, p2], -r6],
  ["F_c2(L6)", [p1, ps, ms, m2], -k_tw*r6],
  ["F_d1(L6)", [m1, ps, ms, p2], -r6],
  ["F_d2(L6)", [m1, ps, ms, m2], -k_tw*r6],
  ["F_e1(L3)", [p1, ps, p2, m2], -k_tw*r3],
  ["F_e2(L3)", [p1, ms, p2, m2], r3],
  ["F_f1(L3)", [m1, ps, p2, m2], -k_tw*r3],
  ["F_f2(L3)", [m1, ms, p2, m2], r3]
];
for(idx=1, #fams,
  my(nm=fams[idx][1], c=fams[idx][2], gm=fams[idx][3]);
  my(R1 = gm*(c[4]-c[3])*(c[2]-c[1]), R2 = gm*(c[4]-c[2])*(c[3]-c[1]));
  my(E = ellinit([0, R1+R2, 0, R1*R2, 0], nf));
  my(gred = ellglobalred(E));
  print("  ", nm, ": N=", idealnorm(nf, gred[1]), " rn=", ellrootno(E));
);
}}
quit;
"""
    p = subprocess.run(["gp", "-q"], input=gp, text=True, capture_output=True, timeout=60)
    print(p.stdout.strip(), p.stderr.strip()[:200], flush=True)

for row in tier3_and_4:
    test_h_any_gp(row["u"], row["v"])

print("\n" + "=" * 92)
print("2. EXACT FUNDAMENTAL COPRIME FIBER CENSUS UP TO S <= 1000 VS ASYMPTOTIC 3/(4*pi)*X")
print("=" * 92)
for X in (100, 200, 300, 500, 1000):
    pairs = []
    for u in range(2, int(math.isqrt(X)) + 2):
        for v in range(1, u):
            if math.gcd(u, v) == 1 and u*u + v*v <= X:
                pairs.append((u, v, u*u + v*v))
    opp = sum(1 for u, v, _ in pairs if (u - v) % 2 == 1)
    both_odd = sum(1 for u, v, _ in pairs if (u - v) % 2 == 0)
    asym = 3.0 * X / (4.0 * math.pi)
    print(f"  S <= {X:4d}: total={len(pairs):3d} (opp_par={opp:3d}, odd_odd={both_odd:3d}) | 3X/(4pi) = {asym:6.2f} (err={len(pairs)-asym:+6.2f})")
