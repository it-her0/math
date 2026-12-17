import Std

namespace MoriFive

theorem nonWieferich :
    2^4 % 5 = 1 ∧ (∀ k : Nat, 0 < k → k < 4 → 2^k % 5 ≠ 1) ∧
    Nat.gcd 5 ((2^4 - 1) / 5) = 1 := by
  refine ⟨by decide, ?_, by decide⟩
  intro k hk hl
  have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl <;> decide

theorem nonMersenne (k : Nat) : 5 ≠ 2^k - 1 := by
  by_cases h : 3 ≤ k
  · have : 2^3 ≤ (2:Nat)^k := Nat.pow_le_pow_right (by decide) h
    omega
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide

def A (n : Nat) := n % 2 = 1 ∧ n % 5 ≠ 0
def B (n : Nat) := n % 5 = 1 ∧ A (n/5)
def sectionHit (n : Nat) := A n ∨ B n
instance (n) : Decidable (A n) := by unfold A; infer_instance
instance (n) : Decidable (B n) := by unfold B; infer_instance
instance (n) : Decidable (sectionHit n) := by unfold sectionHit; infer_instance

theorem A_spec (n : Nat) :
    A n ↔ n % 2 = 1 ∧ ∃ k : Nat, 0 < k ∧ (2^k * n) % 5 = 1 := by
  unfold A
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨h, ?_⟩
    have : n%5 = 1 ∨ n%5 = 2 ∨ n%5 = 3 ∨ n%5 = 4 := by omega
    rcases this with a | a | a | a
    · exact ⟨4, by decide, by rw [Nat.mul_mod, a]⟩
    · exact ⟨3, by decide, by rw [Nat.mul_mod, a]⟩
    · exact ⟨1, by decide, by rw [Nat.mul_mod, a]⟩
    · exact ⟨2, by decide, by rw [Nat.mul_mod, a]⟩
  · rintro ⟨h, k, _, hk⟩
    refine ⟨h, fun hn => ?_⟩
    simp [Nat.mul_mod (2^k) n 5, hn] at hk

theorem B_spec (n : Nat) : B n ↔ ∃ m, A m ∧ n = 5*m + 1 := by
  unfold B
  constructor
  · exact fun h => ⟨n/5, h.2, by omega⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨by omega, by rwa [show (5*m+1)/5 = m by omega]⟩

-- On input n with 5 ∤ n this checks the current index before halving.
def scan (n : Nat) : Nat :=
  if n = 0 ∨ sectionHit n then n else scan (n/2)
termination_by n
decreasing_by omega

-- A nonempty path from B, stopping before testing the last index.
inductive Path : Nat → Nat → Prop where
  | start {y} : B (2*y) → Path (2*y) y
  | step {x y} : Path x (2*y) → ¬sectionHit (2*y) → Path x y

theorem Path.unique {x y z} (h : Path x y) (g : Path z y) : x = z := by
  induction h generalizing z with
  | start hb =>
    cases g with
    | start => rfl
    | step _ hn => exact (hn (.inr hb)).elim
  | step _ hn ih =>
    cases g with
    | start hb => exact (hn (.inr hb)).elim
    | step p _ => exact ih p

theorem finish {x y} (h : Path x y) (hy : y % 5 ≠ 0) :
    Path x (scan y) ∧ sectionHit (scan y) := by
  rw [scan]
  split
  · rename_i e
    exact ⟨h, e.resolve_left (by omega)⟩
  · rename_i e
    have he : 2*(y/2) = y := by
      have odd : y % 2 ≠ 1 := fun ho => e (.inr (.inl ⟨ho, hy⟩))
      omega
    have p : Path x (2*(y/2)) := by rwa [he]
    exact finish (.step p (by rw [he]; exact fun a => e (.inr a))) (by omega)
termination_by y
decreasing_by omega

def P₂ (n : Nat) := scan (n/2)
theorem returns {n} (h : B n) : Path n (P₂ n) ∧ sectionHit (P₂ n) := by
  have he : 2*(n/2) = n := by unfold B A at h; omega
  have p : Path (2*(n/2)) (n/2) := .start (by rwa [he])
  rw [he] at p
  exact finish p (by unfold B at h; omega)

theorem injective {n m} (hn : B n) (hm : B m) (e : P₂ n = P₂ m) : n = m :=
  (returns hn).1.unique (e.symm ▸ (returns hm).1 : Path m (P₂ n))

def R (n : Nat) := P₂ (5*n + 1)
theorem R_inj {n m} (hn : A n) (hm : A m) (e : R n = R m) : n = m := by
  have t := injective ((B_spec _).2 ⟨n, hn, rfl⟩) ((B_spec _).2 ⟨m, hm, rfl⟩) e
  omega

-- Integer coordinates of T₁* T₂*, extended by zero outside the section.
def S (v : Nat → Int) (n : Nat) := if A n then v (R n) else 0
def delta (i n : Nat) : Int := if n = i then 1 else 0

theorem basis {i j} (hi : A i) (e : R i = j) : S (delta j) = delta i := by
  funext n
  by_cases hn : A n
  · have iff : R n = j ↔ n = i := ⟨fun t => R_inj hn hi (t.trans e.symm), by rintro rfl; exact e⟩
    simp [S, delta, hn, iff]
  · have ne : n ≠ i := by rintro rfl; contradiction
    simp [S, delta, hn, ne]

theorem cycles :
    (R 1 = 3 ∧ R 3 = 1) ∧ (R 13 = 33 ∧ R 33 = 83 ∧ R 83 = 13) ∧
    (R 17 = 43 ∧ R 43 = 27 ∧ R 27 = 17) := by decide +kernel

def v (n : Nat) := delta 1 n + delta 3 n
theorem counterexample :
    S (delta 1) = delta 3 ∧ S (delta 3) = delta 1 ∧
    delta 1 ≠ delta 3 ∧ S v = v ∧ v 1 ≠ 0 := by
  have a := basis (by decide : A 3) cycles.1.2
  have b := basis (by decide : A 1) cycles.1.1
  refine ⟨a, b, fun h => absurd (congrFun h 1) (by decide), ?_, by decide⟩
  funext n
  have add : S v n = S (delta 1) n + S (delta 3) n := by
    unfold S v
    split <;> simp
  rw [add, a, b, Int.add_comm]
  rfl

def triple (i j k n : Nat) := delta i n + delta j n + delta k n

theorem fixedTriple {i j k} (hi : A i) (hj : A j) (hk : A k)
    (e : R i = j ∧ R j = k ∧ R k = i) :
    S (triple i j k) = triple i j k := by
  funext n
  have add : S (triple i j k) n = S (delta i) n + S (delta j) n + S (delta k) n := by
    unfold S triple
    split <;> simp
  rw [add, basis hk e.2.2, basis hi e.1, basis hj e.2.1]
  unfold triple
  omega

theorem additional :
    S (triple 13 33 83) = triple 13 33 83 ∧ triple 13 33 83 13 ≠ 0 ∧
    S (triple 17 43 27) = triple 17 43 27 ∧ triple 17 43 27 17 ≠ 0 :=
  ⟨fixedTriple (by decide) (by decide) (by decide) cycles.2.1, by decide,
   fixedTriple (by decide) (by decide) (by decide) cycles.2.2, by decide⟩

#print axioms nonWieferich
#print axioms nonMersenne
#print axioms A_spec
#print axioms B_spec
#print axioms returns
#print axioms injective
#print axioms cycles
#print axioms counterexample
#print axioms additional
end MoriFive
