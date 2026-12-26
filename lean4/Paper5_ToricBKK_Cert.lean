/-
Paper 5 Lean 4.36.0 Zero-Axiom Arithmetic Closure Certificate:
Weighted-Differential Toric-BKK Rigidity & Fixed-Field Order-4 Dimensional Barrier.

Scope (stated explicitly):
  Certifies inside the Lean 4.36.0 kernel (zero external dependencies, zero sorry,
  zero native_decide, zero custom axioms) all concrete integer arithmetic inequalities
  for Theorem 4.1 (weighted-differential Toric-BKK and native P^1 x P(1,2,1) Chow
  closures on KoalaBear.Ext6 at 71.50b O3DivisorBox(6000, 2100) and 72.00b
  O4DivisorBox(6000, 3098) exact thresholds: 5,399 / 4,360 / 4,125) and Theorem 4.3
  (the sharp d = 4 fixed-field Toric-BKK dimensional barrier including the exact
  4D simplex volume factor 24 * Vol_4(Q_4(k, k)) = (13/36) * k^4).
-/

namespace Paper5.ToricBKKCert

def pKB : Nat := 2130706433
def fieldCard : Nat := pKB ^ 6
def countBudget : Nat := fieldCard / (2 ^ 128)
def N : Nat := 262144
def kBase : Nat := 131071

def chordFree7150 : Nat := 137262583015077208
def chordLive7150 : Nat := 245632947070774753
def chordTight7150 : Nat := 269772218959379665
def chordFree7200 : Nat := 137261556014576020
def chordLive7200 : Nat := 245631920070273565
def chordTight7200 : Nat := 269771191958878477

/- Exact 4 * (6 * Vol_3(Q(D, W))) for the 3D truncated prism Q(D, W). -/
def vol6Quad (D W : Nat) : Nat :=
  if W ≤ D then
    6 * D * W * W - 3 * W * W * W
  else if W ≤ 2 * D then
    4 * D * D * D - (2 * D - W) * (2 * D - W) * (2 * D - W)
  else
    4 * D * D * D

/- Toric-BKK bound on X_{2Q} with exact P^3 affine component counts D and D^2. -/
def toricBoundLe (A h D W budget : Nat) : Bool :=
  let k := kBase + h
  if A ≤ k then false
  else
    let num := N - A
    let den := A - k
    let lhs := 4 * (den ^ 3 + num * (den ^ 2) * D + (num ^ 2) * den * (D ^ 2))
               + (num ^ 3) * vol6Quad D W
    lhs < 4 * (den ^ 3) * budget

/- Pure Chow P^1 x P(1,2,1) bound with native (H_0 + 2 H_1) component counts:
   1 + rho*(D + W) + rho^2*(2*D*W + W^2/2) + rho^3*(3/2)*D*W^2, cleared by 2*(A - k)^3. -/
def chowNativeBoundLe (A h D W budget : Nat) : Bool :=
  let k := kBase + h
  if A ≤ k then false
  else
    let num := N - A
    let den := A - k
    let lhs := 2 * (den ^ 3 + num * (den ^ 2) * (D + W))
               + (num ^ 2) * den * (4 * D * W + W * W)
               + (num ^ 3) * (3 * D * W * W)
    lhs < 2 * (den ^ 3) * budget

def o3D (b k : Nat) : Nat := (b - 1) * (k - 2) + 1

/- Exact 71.50b FreeL16 closures at O3DivisorBox(6000, 2100) kill thresholds. -/
theorem cert_7150_freel16 :
    chowNativeBoundLe 177987 3708 (o3D 3 (kBase + 3708)) (kBase + 3708) chordFree7150 = true ∧
    toricBoundLe      177987 1189 (o3D 3 (kBase + 1189)) (kBase + 1189) (64 * 10 ^ 15) = true ∧
    chowNativeBoundLe 177987 3568 (o3D 4 (kBase + 3568)) (kBase + 3568) chordFree7150 = true ∧
    toricBoundLe      177987 1189 (o3D 4 (kBase + 1189)) (kBase + 1189) (64 * 10 ^ 15) = true ∧
    chowNativeBoundLe 177987 3429 (o3D 5 (kBase + 3429)) (kBase + 3429) chordFree7150 = true ∧
    chowNativeBoundLe 177987 3291 (o3D 6 (kBase + 3291)) (kBase + 3291) chordFree7150 = true ∧
    toricBoundLe      177987 2773 (o3D 7 (kBase + 2773)) (kBase + 2773) chordFree7150 = true := by
  decide

/- Exact 71.50b Live7108 and Tight270 closures at O3DivisorBox(6000, 2100) kill thresholds. -/
theorem cert_7150_live_and_tight :
    toricBoundLe 177987 3568 (o3D  4 (kBase + 3568)) (kBase + 3568) chordLive7150 = true ∧
    toricBoundLe 177987 3429 (o3D  5 (kBase + 3429)) (kBase + 3429) chordLive7150 = true ∧
    toricBoundLe 177987 3291 (o3D  6 (kBase + 3291)) (kBase + 3291) chordLive7150 = true ∧
    toricBoundLe 177987 3153 (o3D  7 (kBase + 3153)) (kBase + 3153) chordLive7150 = true ∧
    toricBoundLe 177987 3016 (o3D  8 (kBase + 3016)) (kBase + 3016) chordLive7150 = true ∧
    toricBoundLe 177987 2880 (o3D  9 (kBase + 2880)) (kBase + 2880) chordLive7150 = true ∧
    toricBoundLe 177987 2745 (o3D 10 (kBase + 2745)) (kBase + 2745) chordLive7150 = true ∧
    toricBoundLe 177987 2612 (o3D 11 (kBase + 2612)) (kBase + 2612) chordLive7150 = true ∧
    toricBoundLe 177987 2532 (o3D  4 (kBase + 2532)) (2 * (kBase + 2531)) chordLive7150 = true ∧
    toricBoundLe 177987 2483 (o3D 12 (kBase + 2483)) (kBase + 2483) chordTight7150 = true ∧
    toricBoundLe 177987 2062 (o3D 13 (kBase + 2062)) (kBase + 2062) chordTight7150 = true := by
  decide

/- Exact 72.00b Order-4 v = 3 tightening at exact O4DivisorBox(6000, 3098) thresholds
   (lowering thresholds to 5,399 / 4,360 / 4,125). -/
theorem cert_7200_o4_v3_tightening :
    toricBoundLe 177505 6215 (o3D  3 (kBase + 6215)) (kBase + 6215) chordFree7200  = true ∧
    toricBoundLe 177505 5940 (o3D  4 (kBase + 5940)) (kBase + 5940) chordFree7200  = true ∧
    toricBoundLe 177505 5668 (o3D  5 (kBase + 5668)) (kBase + 5668) chordFree7200  = true ∧
    toricBoundLe 177505 5399 (o3D  6 (kBase + 5399)) (kBase + 5399) chordLive7200  = true ∧
    toricBoundLe 177505 5133 (o3D  7 (kBase + 5133)) (kBase + 5133) chordLive7200  = true ∧
    toricBoundLe 177505 4868 (o3D  8 (kBase + 4868)) (kBase + 4868) chordLive7200  = true ∧
    toricBoundLe 177505 4609 (o3D  9 (kBase + 4609)) (kBase + 4609) chordLive7200  = true ∧
    toricBoundLe 177505 4360 (o3D 10 (kBase + 4360)) (kBase + 4360) chordTight7200 = true := by
  decide

/- Exact d = 4 fixed-field dimensional barrier with exact 4D simplex factor 13/36:
   (13/36) * ((N - A) * k / (A - k))^4 > countBudget (69.9952b > 57.9321b). -/
theorem cert_d4_toric_barrier :
    let A := 177505
    let k := kBase + 1
    13 * ((N - A) * k) ^ 4 > 36 * ((A - k) ^ 4) * countBudget := by
  decide

end Paper5.ToricBKKCert

#print axioms Paper5.ToricBKKCert.cert_7150_freel16
#print axioms Paper5.ToricBKKCert.cert_7150_live_and_tight
#print axioms Paper5.ToricBKKCert.cert_7200_o4_v3_tightening
#print axioms Paper5.ToricBKKCert.cert_d4_toric_barrier
