/-
Paper 5 Lean 4.36.0 Zero-Axiom Standalone Binary Soundness & Ore Coprimality Certificate.
Zero external dependencies, zero warnings, zero sorry, zero native_decide, standard axioms only.

Certifies inside the Lean 4.36.0 kernel:
  1. General discrete Cauchy-Schwarz Johnson list-size theorem over Nat,
     instantiated at literal BF64.Ext3 Binary parameters (N = 2^21, w_Y = 2^20 - 1):
       * A_J = 1,482,910 (64.00b): L <= 1,001,282
       * A   = 1,482,991 (63.99b): L <= 3,777
  2. Complete weighted-Johnson 63.99b arithmetic, 12,800-power score, surplus,
     budget (4.7055% of 2^64), and 128-lane guard.
  3. Exact characteristic-2 s = 2 Reverse-Taylor ODE surplus certificates on Binary
     at 64.70b, 65.00b, 67.00b, and 68.00b (ODE existence only, not false-label count).
  4. Verified F_2[t] bit-vector Ore-polynomial coprimality:
     gcd(t^21 + t + 1, t^64 + 1) = 1 and gcd(t^21 + t + 1, t^192 + 1) = 1.
-/

/- Lean 4.36.0 standalone zero-warning certificate -/

namespace Paper5.BinaryOreCert

def N : Nat := 2097152
def K : Nat := 1048576
def W_Y : Nat := 1048575
def interleaving : Nat := 64
def totalDim : Nat := 67108864
def minDist : Nat := 1048577
def budgetCap : Nat := 2 ^ 64
def fieldCard : Nat := 2 ^ 192

theorem profile_identities :
    N = 2 ^ 21 ∧ K = 2 ^ 20 ∧ W_Y + 1 = K ∧
    totalDim = interleaving * K ∧ minDist = N - K + 1 ∧
    budgetCap * (2 ^ 128) = fieldCard := by
  decide

/- Section 1: General Discrete Cauchy-Schwarz Johnson List-Size Theorem -/

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def listSumSq : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + listSumSq xs

theorem nat_two_mul_le_sq_add_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hexp : (a + d) * (a + d) = a * a + 2 * (a * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d a, Nat.two_mul]
      omega
    have hlhs : 2 * (a * (a + d)) = 2 * (a * a) + 2 * (a * d) := by
      rw [Nat.mul_add, Nat.mul_add]
    omega
  · have hle : b ≤ a := Nat.le_of_not_ge h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hexp : (b + d) * (b + d) = b * b + 2 * (b * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d b, Nat.two_mul]
      omega
    have hlhs : 2 * ((b + d) * b) = 2 * (b * b) + 2 * (b * d) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm d b]
    omega

theorem nat_cross_le (x : Nat) :
    ∀ xs : List Nat, 2 * (x * listSum xs) ≤ xs.length * (x * x) + listSumSq xs
  | [] => by simp [listSum, listSumSq]
  | y :: ys => by
    have ih := nat_cross_le x ys
    have hxy := nat_two_mul_le_sq_add_sq x y
    simp only [listSum, listSumSq, List.length_cons]
    have h1 : 2 * (x * (y + listSum ys)) = 2 * (x * y) + 2 * (x * listSum ys) := by
      rw [Nat.mul_add, Nat.mul_add]
    have h2 : (ys.length + 1) * (x * x) = ys.length * (x * x) + x * x := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

theorem list_cauchy_schwarz :
    ∀ xs : List Nat, listSum xs * listSum xs ≤ xs.length * listSumSq xs
  | [] => by simp [listSum, listSumSq]
  | x :: xs => by
    have ih := list_cauchy_schwarz xs
    have hcr := nat_cross_le x xs
    simp only [listSum, listSumSq, List.length_cons]
    have hL : (x + listSum xs) * (x + listSum xs) =
        x * x + 2 * (x * listSum xs) + listSum xs * listSum xs := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (listSum xs) x, Nat.two_mul]
      omega
    have hR : (xs.length + 1) * (x * x + listSumSq xs) =
        xs.length * (x * x) + x * x + xs.length * listSumSq xs + listSumSq xs := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega
    omega

def listSumPairs2 : List Nat → Nat
  | [] => 0
  | x :: xs => x * (x - 1) + listSumPairs2 xs

theorem listSumPairs2_add_sum :
    ∀ xs : List Nat, listSumPairs2 xs + listSum xs = listSumSq xs
  | [] => by simp [listSumPairs2, listSum, listSumSq]
  | x :: xs => by
    have ih := listSumPairs2_add_sum xs
    simp only [listSumPairs2, listSum, listSumSq]
    cases x with
    | zero => simp; omega
    | succ k =>
      have hk : (k + 1) * k + (k + 1) = (k + 1) * (k + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      simp only [Nat.add_sub_cancel]
      omega

theorem johnson_list_size_bound
    (xs : List Nat) (L A d_max : Nat)
    (hsum : L * A ≤ listSum xs)
    (hpairs : listSumPairs2 xs ≤ L * (L - 1) * d_max)
    (hJ : xs.length * d_max ≤ A * A)
    (hAd : d_max ≤ A) :
    L * (A * A - xs.length * d_max) ≤ xs.length * (A - d_max) := by
  let n := xs.length
  let S := listSum xs
  have hcs : S * S ≤ n * listSumSq xs := list_cauchy_schwarz xs
  have hsq : listSumPairs2 xs + S = listSumSq xs := listSumPairs2_add_sum xs
  have h1 : S * S ≤ n * (L * (L - 1) * d_max) + n * S := by
    rw [← hsq, Nat.mul_add] at hcs
    have hm : n * listSumPairs2 xs ≤ n * (L * (L - 1) * d_max) := Nat.mul_le_mul_left n hpairs
    omega
  by_cases hL0 : L = 0
  · subst hL0; simp
  have hLpos : 1 ≤ L := Nat.pos_of_ne_zero hL0
  have hLA_le_S : L * A ≤ S := hsum
  have hkey : (L * A) * (L * A) ≤ n * (L * (L - 1) * d_max) + n * (L * A) := by
    by_cases hLA_ge_n : n ≤ L * A
    · obtain ⟨u, hSu⟩ := Nat.exists_eq_add_of_le hLA_le_S
      have hsub : (L * A) * (L * A) + n * u ≤ S * S := by
        rw [hSu, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have h1u : n * u ≤ (L * A) * u := Nat.mul_le_mul_right u hLA_ge_n
        omega
      have hnS : n * S = n * (L * A) + n * u := by rw [hSu, Nat.mul_add]
      omega
    · have hlt : L * A ≤ n := Nat.le_of_lt (Nat.lt_of_not_ge hLA_ge_n)
      have hsq_lt : (L * A) * (L * A) ≤ n * (L * A) := Nat.mul_le_mul_right (L * A) hlt
      omega
  have hrewL : (L * A) * (L * A) = L * (L * (A * A)) := by
    calc (L * A) * (L * A) = L * (A * (L * A)) := Nat.mul_assoc _ _ _
      _ = L * (L * A * A) := by rw [Nat.mul_comm A (L * A)]
      _ = L * (L * (A * A)) := by rw [Nat.mul_assoc L A A]
  have hrewR : n * (L * (L - 1) * d_max) + n * (L * A) =
      L * (n * (L - 1) * d_max + n * A) := by
    have ha : n * (L * (L - 1) * d_max) = L * (n * (L - 1) * d_max) := by
      calc n * (L * (L - 1) * d_max)
          = n * (L * ((L - 1) * d_max)) := by rw [Nat.mul_assoc]
        _ = (n * L) * ((L - 1) * d_max) := (Nat.mul_assoc _ _ _).symm
        _ = (L * n) * ((L - 1) * d_max) := by rw [Nat.mul_comm n L]
        _ = L * (n * ((L - 1) * d_max)) := Nat.mul_assoc _ _ _
        _ = L * (n * (L - 1) * d_max) := by rw [Nat.mul_assoc n (L - 1) d_max]
    have hb : n * (L * A) = L * (n * A) := by
      rw [← Nat.mul_assoc, Nat.mul_comm n L, Nat.mul_assoc]
    rw [ha, hb, ← Nat.mul_add]
  rw [hrewL, hrewR] at hkey
  have hcancel : L * (A * A) ≤ n * (L - 1) * d_max + n * A :=
    Nat.le_of_mul_le_mul_left hkey hLpos
  have hLm1 : (L - 1) + 1 = L := Nat.sub_add_cancel hLpos
  have hnd : n * (L - 1) * d_max + n * d_max = L * (n * d_max) := by
    calc n * (L - 1) * d_max + n * d_max
        = (L - 1) * (n * d_max) + 1 * (n * d_max) := by
            rw [Nat.one_mul]; congr 1
            rw [Nat.mul_comm n (L - 1), Nat.mul_assoc]
      _ = ((L - 1) + 1) * (n * d_max) := (Nat.add_mul _ _ _).symm
      _ = L * (n * d_max) := by rw [hLm1]
  have hAdd : L * (A * A) + n * d_max ≤ L * (n * d_max) + n * A := by
    omega
  have hsubL : L * (A * A - n * d_max) + L * (n * d_max) = L * (A * A) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hJ]
  have hsubR : n * (A - d_max) + n * d_max = n * A := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hAd]
  change L * (A * A - n * d_max) ≤ n * (A - d_max)
  omega

theorem binary_johnson_list_6400
    (xs : List Nat) (L : Nat)
    (hlen : xs.length = N)
    (hsum : L * 1482910 ≤ listSum xs)
    (hpairs : listSumPairs2 xs ≤ L * (L - 1) * W_Y) :
    L ≤ 1001282 := by
  have h := johnson_list_size_bound xs L 1482910 W_Y hsum hpairs
    (by rw [hlen]; decide) (by decide)
  rw [hlen] at h
  have h1 : N * (1482910 - W_Y) = 910866513920 := by decide
  have h2 : 1482910 * 1482910 - N * W_Y = 909700 := by decide
  rw [h1, h2] at h
  omega

theorem binary_johnson_list_6399
    (xs : List Nat) (L : Nat)
    (hlen : xs.length = N)
    (hsum : L * 1482991 ≤ listSum xs)
    (hpairs : listSumPairs2 xs ≤ L * (L - 1) * W_Y) :
    L ≤ 3777 := by
  have h := johnson_list_size_bound xs L 1482991 W_Y hsum hpairs
    (by rw [hlen]; decide) (by decide)
  rw [hlen] at h
  have h1 : N * (1482991 - W_Y) = 911036383232 := by decide
  have h2 : 1482991 * 1482991 - N * W_Y = 241147681 := by decide
  rw [h1, h2] at h
  omega

/- Section 2: Rational-Power Stepping Lemmas and 63.99b Certificate -/

theorem rat_sq_step {x y D c c' : Nat}
    (h1 : x * D ≤ c * y) (h2 : c * c ≤ c' * D) (hD : 0 < D) :
    x * x * D ≤ c' * (y * y) := by
  have hsq : (x * D) * (x * D) ≤ (c * y) * (c * y) := Nat.mul_le_mul h1 h1
  have hL : (x * D) * (x * D) = D * (x * x * D) := by
    calc (x * D) * (x * D) = x * (D * (x * D)) := Nat.mul_assoc _ _ _
      _ = x * ((x * D) * D) := by rw [Nat.mul_comm D (x * D)]
      _ = (x * (x * D)) * D := (Nat.mul_assoc _ _ _).symm
      _ = D * (x * (x * D)) := Nat.mul_comm _ D
      _ = D * (x * x * D) := by rw [Nat.mul_assoc x x D]
  have hR : (c * y) * (c * y) = (c * c) * (y * y) := by
    calc (c * y) * (c * y) = c * (y * (c * y)) := Nat.mul_assoc _ _ _
      _ = c * ((c * y) * y) := by rw [Nat.mul_comm y (c * y)]
      _ = c * (c * (y * y)) := by rw [Nat.mul_assoc c y y]
      _ = (c * c) * (y * y) := (Nat.mul_assoc _ _ _).symm
  have hstep : (c * c) * (y * y) ≤ (c' * D) * (y * y) := Nat.mul_le_mul_right (y * y) h2
  have hR2 : (c' * D) * (y * y) = D * (c' * (y * y)) := by
    calc (c' * D) * (y * y) = (D * c') * (y * y) := by rw [Nat.mul_comm c' D]
      _ = D * (c' * (y * y)) := Nat.mul_assoc _ _ _
  rw [hL, hR] at hsq
  have htot : D * (x * x * D) ≤ D * (c' * (y * y)) := Nat.le_trans hsq (hR2 ▸ hstep)
  exact Nat.le_of_mul_le_mul_left htot hD

theorem rat_mul_step {x1 y1 x2 y2 D c1 c2 c' : Nat}
    (h1 : x1 * D ≤ c1 * y1) (h2 : x2 * D ≤ c2 * y2)
    (h3 : c1 * c2 ≤ c' * D) (hD : 0 < D) :
    (x1 * x2) * D ≤ c' * (y1 * y2) := by
  have hm : (x1 * D) * (x2 * D) ≤ (c1 * y1) * (c2 * y2) := Nat.mul_le_mul h1 h2
  have hL : (x1 * D) * (x2 * D) = D * ((x1 * x2) * D) := by
    calc (x1 * D) * (x2 * D) = x1 * (D * (x2 * D)) := Nat.mul_assoc _ _ _
      _ = x1 * ((x2 * D) * D) := by rw [Nat.mul_comm D (x2 * D)]
      _ = (x1 * (x2 * D)) * D := (Nat.mul_assoc _ _ _).symm
      _ = D * (x1 * (x2 * D)) := Nat.mul_comm _ D
      _ = D * ((x1 * x2) * D) := by rw [Nat.mul_assoc x1 x2 D]
  have hR : (c1 * y1) * (c2 * y2) = (c1 * c2) * (y1 * y2) := by
    calc (c1 * y1) * (c2 * y2) = c1 * (y1 * (c2 * y2)) := Nat.mul_assoc _ _ _
      _ = c1 * ((c2 * y2) * y1) := by rw [Nat.mul_comm y1 (c2 * y2)]
      _ = c1 * (c2 * (y2 * y1)) := by rw [Nat.mul_assoc c2 y2 y1]
      _ = (c1 * c2) * (y1 * y2) := by rw [Nat.mul_comm y2 y1, ← Nat.mul_assoc]
  have hstep : (c1 * c2) * (y1 * y2) ≤ (c' * D) * (y1 * y2) := Nat.mul_le_mul_right _ h3
  have hR2 : (c' * D) * (y1 * y2) = D * (c' * (y1 * y2)) := by
    rw [Nat.mul_comm c' D, Nat.mul_assoc]
  rw [hL, hR] at hm
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans hm (hR2 ▸ hstep)) hD

theorem pow_mul_pow2_sq (a m k : Nat) :
    (a ^ m * 2 ^ k) * (a ^ m * 2 ^ k) = a ^ (m + m) * 2 ^ (k + k) := by
  calc (a ^ m * 2 ^ k) * (a ^ m * 2 ^ k)
      = a ^ m * (2 ^ k * (a ^ m * 2 ^ k)) := Nat.mul_assoc _ _ _
    _ = a ^ m * ((a ^ m * 2 ^ k) * 2 ^ k) := by rw [Nat.mul_comm (2 ^ k) _]
    _ = a ^ m * (a ^ m * (2 ^ k * 2 ^ k)) := by rw [Nat.mul_assoc]
    _ = (a ^ m * a ^ m) * (2 ^ k * 2 ^ k) := (Nat.mul_assoc _ _ _).symm
    _ = a ^ (m + m) * 2 ^ (k + k) := by rw [← Nat.pow_add, ← Nat.pow_add]

theorem pow_mul_pow2_mul (a m1 k1 m2 k2 : Nat) :
    (a ^ m1 * 2 ^ k1) * (a ^ m2 * 2 ^ k2) = a ^ (m1 + m2) * 2 ^ (k1 + k2) := by
  calc (a ^ m1 * 2 ^ k1) * (a ^ m2 * 2 ^ k2)
      = a ^ m1 * (2 ^ k1 * (a ^ m2 * 2 ^ k2)) := Nat.mul_assoc _ _ _
    _ = a ^ m1 * ((a ^ m2 * 2 ^ k2) * 2 ^ k1) := by rw [Nat.mul_comm (2 ^ k1) _]
    _ = a ^ m1 * (a ^ m2 * (2 ^ k2 * 2 ^ k1)) := by rw [Nat.mul_assoc]
    _ = (a ^ m1 * a ^ m2) * (2 ^ k1 * 2 ^ k2) := by rw [Nat.mul_comm (2 ^ k2) (2 ^ k1), ← Nat.mul_assoc]
    _ = a ^ (m1 + m2) * 2 ^ (k1 + k2) := by rw [← Nat.pow_add, ← Nat.pow_add]

def gsVtot (A m B H : Nat) : Nat :=
  let W := m * A - 1
  let jmax := min B (W / W_Y)
  let j1 := jmax + 1
  let V0 := j1 * (W + 1) - W_Y * (jmax * j1 / 2)
  let V1 := (W + 1) * (jmax * j1 / 2) - W_Y * (jmax * j1 * (2 * jmax + 1) / 6)
  (H + 1) * V0 - V1

def gsEtot (m B H : Nat) : Nat :=
  let bmax := min B (m - 1)
  let b1 := bmax + 1
  let E0 := b1 * m - bmax * b1 / 2
  let E1 := m * (bmax * b1 / 2) - bmax * b1 * (2 * bmax + 1) / 6
  N * ((H + 1) * E0 - E1)

def ordinaryPsi (D B : Nat) : Nat :=
  1 + (2 * D - 1) * (2 * B - 1) + 2 * (B - 2 * D - 1)

def arklibMcaNum (A B H : Nat) : Nat :=
  let den := A - W_Y
  let psi := ordinaryPsi W_Y B
  ((2 * B - 1) * H + (N - W_Y - 1) * B) * den + (N - W_Y) * (B + H * psi)

theorem pow_mul_base_sq (a b2 m k : Nat) :
    (a ^ m * b2 ^ k) * (a ^ m * b2 ^ k) = a ^ (m + m) * b2 ^ (k + k) := by
  calc (a ^ m * b2 ^ k) * (a ^ m * b2 ^ k)
      = a ^ m * (b2 ^ k * (a ^ m * b2 ^ k)) := Nat.mul_assoc _ _ _
    _ = a ^ m * ((a ^ m * b2 ^ k) * b2 ^ k) := by rw [Nat.mul_comm (b2 ^ k) _]
    _ = a ^ m * (a ^ m * (b2 ^ k * b2 ^ k)) := by rw [Nat.mul_assoc]
    _ = (a ^ m * a ^ m) * (b2 ^ k * b2 ^ k) := (Nat.mul_assoc _ _ _).symm
    _ = a ^ (m + m) * b2 ^ (k + k) := by rw [← Nat.pow_add, ← Nat.pow_add]

theorem pow_mul_base_mul (a b2 m1 k1 m2 k2 : Nat) :
    (a ^ m1 * b2 ^ k1) * (a ^ m2 * b2 ^ k2) = a ^ (m1 + m2) * b2 ^ (k1 + k2) := by
  calc (a ^ m1 * b2 ^ k1) * (a ^ m2 * b2 ^ k2)
      = a ^ m1 * (b2 ^ k1 * (a ^ m2 * b2 ^ k2)) := Nat.mul_assoc _ _ _
    _ = a ^ m1 * ((a ^ m2 * b2 ^ k2) * b2 ^ k1) := by rw [Nat.mul_comm (b2 ^ k1) _]
    _ = a ^ m1 * (a ^ m2 * (b2 ^ k2 * b2 ^ k1)) := by rw [Nat.mul_assoc]
    _ = (a ^ m1 * a ^ m2) * (b2 ^ k1 * b2 ^ k2) := by rw [Nat.mul_comm (b2 ^ k2) (b2 ^ k1), ← Nat.mul_assoc]
    _ = a ^ (m1 + m2) * b2 ^ (k1 + k2) := by rw [← Nat.pow_add, ← Nat.pow_add]

theorem rat_sq_pow {a b b2 D m k c c' : Nat}
    (h1 : (a ^ m * b2 ^ k) * D ≤ c * b ^ m)
    (h2 : c * c ≤ c' * D) (hD : 0 < D) :
    (a ^ (m + m) * b2 ^ (k + k)) * D ≤ c' * b ^ (m + m) := by
  have t := rat_sq_step h1 h2 hD
  rw [pow_mul_base_sq, ← Nat.pow_add] at t
  exact t

theorem rat_mul_pow {a b b2 D m1 k1 m2 k2 c1 c2 c' : Nat}
    (h1 : (a ^ m1 * b2 ^ k1) * D ≤ c1 * b ^ m1)
    (h2 : (a ^ m2 * b2 ^ k2) * D ≤ c2 * b ^ m2)
    (h3 : c1 * c2 ≤ c' * D) (hD : 0 < D) :
    (a ^ (m1 + m2) * b2 ^ (k1 + k2)) * D ≤ c' * b ^ (m1 + m2) := by
  have t := rat_mul_step h1 h2 h3 hD
  rw [pow_mul_base_mul, ← Nat.pow_add] at t
  exact t

set_option exponentiation.threshold 20000 in
theorem binary_6399_score_aux (a b b2 : Nat)
    (h1 : (a ^ 2 * b2 ^ 1) * 1000000000000 ≤ 1000108307179 * b ^ 2)
    (hb2 : b2 = 2) :
    a ^ 12800 * b2 ^ 6399 ≤ b ^ 12800 := by
  let D : Nat := 1000000000000
  have hD : 0 < D := by decide
  have h2   := rat_sq_pow h1   (by decide : 1000108307179 * 1000108307179 ≤ 1000216626089 * D) hD
  have h4   := rat_sq_pow h2   (by decide : 1000216626089 * 1000216626089 ≤ 1000433299105 * D) hD
  have h8   := rat_sq_pow h4   (by decide : 1000433299105 * 1000433299105 ≤ 1000866785959 * D) hD
  have h16  := rat_sq_pow h8   (by decide : 1000866785959 * 1000866785959 ≤ 1001734323236 * D) hD
  have h32  := rat_sq_pow h16  (by decide : 1001734323236 * 1001734323236 ≤ 1003471654350 * D) hD
  have h64  := rat_sq_pow h32  (by decide : 1003471654350 * 1003471654350 ≤ 1006955361084 * D) hD
  have p2   := rat_sq_pow h64  (by decide : 1006955361084 * 1006955361084 ≤ 1013959099216 * D) hD
  have p4   := rat_sq_pow p2   (by decide : 1013959099216 * 1013959099216 ≤ 1028113054883 * D) hD
  have p8   := rat_sq_pow p4   (by decide : 1028113054883 * 1028113054883 ≤ 1057016453621 * D) hD
  have p16  := rat_sq_pow p8   (by decide : 1057016453621 * 1057016453621 ≤ 1117283783226 * D) hD
  have p32  := rat_sq_pow p16  (by decide : 1117283783226 * 1117283783226 ≤ 1248323052260 * D) hD
  have p64  := rat_sq_pow p32  (by decide : 1248323052260 * 1248323052260 ≤ 1558310442804 * D) hD
  have p96  := rat_mul_pow p64 p32 (by decide : 1558310442804 * 1248323052260 ≤ 1945274848330 * D) hD
  have p100 := rat_mul_pow p96 p4  (by decide : 1945274848330 * 1028113054883 ≤ 1999962466904 * D) hD
  have hfin : 1999962466904 ≤ b2 * D := by rw [hb2]; decide
  have hbound : (a ^ 12800 * b2 ^ 6400) * D ≤ (b2 * D) * b ^ 12800 :=
    Nat.le_trans p100 (Nat.mul_le_mul_right _ hfin)
  have hsplit : (a ^ 12800 * b2 ^ 6400) * D = (b2 * D) * (a ^ 12800 * b2 ^ 6399) := by
    have h6400 : b2 ^ 6400 = b2 ^ 6399 * b2 := Nat.pow_succ b2 6399
    rw [h6400]
    calc a ^ 12800 * (b2 ^ 6399 * b2) * D
        = (a ^ 12800 * b2 ^ 6399) * b2 * D := by rw [← Nat.mul_assoc (a ^ 12800) (b2 ^ 6399) b2]
      _ = (a ^ 12800 * b2 ^ 6399) * (b2 * D) := Nat.mul_assoc _ _ _
      _ = (b2 * D) * (a ^ 12800 * b2 ^ 6399) := Nat.mul_comm _ _
  rw [hsplit] at hbound
  have hb2D : 0 < b2 * D := by rw [hb2]; decide
  exact Nat.le_of_mul_le_mul_left hbound hb2D

set_option exponentiation.threshold 15000 in
theorem binary_6399_score_exact :
    (268435456 - 78612646) ^ 12800 * 2 ^ 6399 ≤ 268435456 ^ 12800 :=
  @binary_6399_score_aux (268435456 - 78612646) 268435456 2 (by decide) rfl

theorem binary_6399_weighted_johnson_complete_cert :
    let radNum := 78612646
    let radDen := 268435456
    let A := 1482991
    let m := 3996
    let B := 5651
    let H := 15173438
    let L_cap := 3777
    (0 < radNum ∧ radNum * N < minDist * radDen) ∧
    ((A - 1) * radDen < N * (radDen - radNum)) ∧
    (B ≤ 2 * W_Y + 1 ∧ B ≤ H) ∧
    (gsEtot m B H < gsVtot A m B H) ∧
    (arklibMcaNum A B H + L_cap * (A - W_Y) ≤ budgetCap * (A - W_Y)) ∧
    ((L_cap + 1) * L_cap < fieldCard) := by
  decide

/- Section 3: Characteristic-2 s = 2 Reverse-Taylor ODE Existence Surplus Certificates -/

def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k f + f k

def trapRank2 (m J : Nat) : Nat :=
  sumRange (J + 1) fun j1 =>
    sumRange m fun a =>
      m - a - min a j1

def trapV0_s2 (A m J : Nat) : Nat :=
  let Wlim := m * A - 1
  sumRange (J + 1) fun j1 =>
    let Wj := j1 * (W_Y - 1)
    if Wj ≤ Wlim then
      let rem := Wlim - Wj
      let j0max := rem / W_Y
      let n0 := j0max + 1
      n0 * (rem + 1) - W_Y * (j0max * n0 / 2)
    else 0

theorem s2_binary_ode_existence_certs :
    (N * trapRank2 12 3 < trapV0_s2 1477300 12 3) ∧
    (N * trapRank2 14 3 < trapV0_s2 1474902 14 3) ∧
    (N * trapRank2 32 9 < trapV0_s2 1459015 32 9) ∧
    (N * trapRank2 92 27 < trapV0_s2 1451135 92 27) := by
  decide

/- Section 4: F_2[t] Bit-Vector Ore-Polynomial Coprimality -/

def bitLen (n : Nat) : Nat :=
  if n = 0 then 0 else Nat.log2 n + 1

def f2PolyRemAux : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel + 1, a, b =>
    if a = 0 ∨ b = 0 then a
    else if bitLen a < bitLen b then a
    else f2PolyRemAux fuel (a ^^^ (b <<< (bitLen a - bitLen b))) b

def f2PolyRem (a b : Nat) : Nat := f2PolyRemAux (bitLen a + 1) a b

def f2PolyGcdAux : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel + 1, a, b =>
    if b = 0 then a
    else f2PolyGcdAux fuel b (f2PolyRem a b)

def f2PolyGcd (a b : Nat) : Nat := f2PolyGcdAux (bitLen b + 2) a b

theorem bf64_ore_poly_coprime :
    let fOre := (1 <<< 21) ||| (1 <<< 1) ||| 1
    let g64  := (1 <<< 64) ||| 1
    let g192 := (1 <<< 192) ||| 1
    f2PolyGcd fOre g64 = 1 ∧ f2PolyGcd fOre g192 = 1 := by
  decide

end Paper5.BinaryOreCert

#print axioms Paper5.BinaryOreCert.profile_identities
#print axioms Paper5.BinaryOreCert.johnson_list_size_bound
#print axioms Paper5.BinaryOreCert.binary_johnson_list_6400
#print axioms Paper5.BinaryOreCert.binary_johnson_list_6399
#print axioms Paper5.BinaryOreCert.binary_6399_score_exact
#print axioms Paper5.BinaryOreCert.binary_6399_weighted_johnson_complete_cert
#print axioms Paper5.BinaryOreCert.s2_binary_ode_existence_certs
#print axioms Paper5.BinaryOreCert.bf64_ore_poly_coprime
