import Std

namespace Frame

abbrev Exponents := Nat → Nat → Nat
abbrev Choice := Nat → Nat

def sigma (n : Nat) (f : Nat → Nat) := ((List.range n).map f).sum

theorem sigma_zero (f : Nat → Nat) : sigma 0 f = 0 := rfl

theorem sigma_succ (n : Nat) (f : Nat → Nat) :
    sigma (n+1) f = sigma n f + f n := by simp [sigma, List.range_succ]

theorem sigma_split {f g h t : Nat → Nat} (n : Nat)
    (e : ∀ i, i < n → f i + g i = h i + t i) :
    sigma n f + sigma n g = sigma n h + sigma n t := by
  induction n with
  | zero => simp [sigma_zero]
  | succ n ih =>
    simp only [sigma_succ]
    have := ih (fun i hi => e i (by omega))
    have := e n (by omega)
    omega

theorem sigma_order {f g : Nat → Nat} (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sigma n f ≤ sigma n g ∧ (sigma n f = sigma n g → ∀ i, i < n → f i = g i) := by
  induction n with
  | zero => simp [sigma_zero]
  | succ n ih =>
    rw [sigma_succ, sigma_succ]
    obtain ⟨hle, he⟩ := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    refine ⟨by omega, ?_⟩
    intro eq i hi
    by_cases e : i = n
    · subst i; omega
    · exact he (by omega) i (by omega)

def IsPerm (p : Nat) (s : Choice) := ((List.range p).map s).Perm (List.range p)

theorem perm_sum {p : Nat} {s : Choice} (hs : IsPerm p s) (f : Nat → Nat) :
    sigma p (fun j => f (s j)) = sigma p f := by
  have aux : ∀ a b : List Nat, a.Perm b → a.sum = b.sum := by
    intro a b h
    induction h with
    | nil => rfl
    | cons x h ih => simp [ih]
    | swap x y t => simp only [List.sum_cons]; omega
    | trans _ _ h g => exact h.trans g
  have h := aux _ _ (List.Perm.map f hs)
  rw [List.map_map] at h
  exact h

theorem perm_lt {p j : Nat} {s : Choice} (hs : IsPerm p s) (hj : j < p) : s j < p :=
  List.mem_range.mp (hs.mem_iff.mp (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))

def flag (i j : Nat) := if i = j then 1 else 0

theorem sigma_flag {n j : Nat} (h : j < n) : sigma n (fun i => flag i j) = 1 := by
  suffices ∀ n, sigma n (fun i => flag i j) = if j < n then 1 else 0 by
    rw [this, ite_eq_left h]
  intro m
  induction m with
  | zero => simp [sigma_zero]
  | succ m ih =>
    rw [sigma_succ, ih, flag]
    split <;> split <;> split <;> omega

def row (p : Nat) (a : Exponents) (i : Nat) := sigma p (a i)
def col (n : Nat) (a : Exponents) (j : Nat) := sigma n (fun i => a i j)
def diag (k p : Nat) (a : Exponents) := sigma p (fun j => a (k+j) j)
def Supply (k p t : Nat) (a : Exponents) := ∀ j, j < p → t ≤ a (k+j) j
def Fixed (p : Nat) (s : Choice) := ∀ j, j < p → s j = j

-- Select one permutation term of F in place of one diagonal product.
def replace (k p : Nat) (a : Exponents) (s : Choice) : Exponents := fun i j =>
  if j < p then a i j - flag i (k+j) + flag i (k+s j) else a i j

variable {k p : Nat} {s : Choice} {a : Exponents}

theorem replace_cell (h : Supply k p 1 a) (s : Choice) (i j : Nat) (hj : j < p) :
    replace k p a s i j + flag i (k+j) = a i j + flag i (k+s j) := by
  rw [replace, ite_eq_left hj]
  have := h j hj
  by_cases e : i = k+j
  · subst i; simp only [flag, ↓reduceIte]; omega
  · simp [flag, e]

theorem replace_row (h : Supply k p 1 a) (hs : IsPerm p s) (i : Nat) :
    row p (replace k p a s) i = row p a i := by
  have e := sigma_split p (f := replace k p a s i) (g := fun j => flag i (k+j))
    (h := a i) (t := fun j => flag i (k+s j)) (replace_cell h s i)
  rw [perm_sum hs (fun j => flag i (k+j))] at e
  exact Nat.add_right_cancel e

theorem replace_col (h : Supply k p 1 a) (hs : IsPerm p s) (j : Nat) (hj : j < p) :
    col (k+p) (replace k p a s) j = col (k+p) a j := by
  have e := sigma_split (k+p) (f := fun i => replace k p a s i j)
    (g := fun i => flag i (k+j)) (h := fun i => a i j) (t := fun i => flag i (k+s j))
    (fun i _ => replace_cell h s i j hj)
  have := perm_lt hs hj
  rw [sigma_flag (by omega : k+j < k+p), sigma_flag (by omega : k+s j < k+p)] at e
  exact Nat.add_right_cancel e

theorem fixed_eq (h : Supply k p 1 a) (hs : Fixed p s) : replace k p a s = a := by
  funext i j
  by_cases hj : j < p
  · have e := replace_cell h s i j hj
    rw [hs j hj] at e
    exact Nat.add_right_cancel e
  · simp [replace,hj]

theorem replace_diag (h : Supply k p 1 a) (s : Choice) :
    diag k p (replace k p a s) ≤ diag k p a ∧
    (diag k p (replace k p a s) = diag k p a → Fixed p s) := by
  have e : ∀ j, j < p → replace k p a s (k+j) j + 1 = a (k+j) j + flag (k+j) (k+s j) := by
    intro j hj
    simpa [flag] using replace_cell h s (k+j) j hj
  have g := sigma_order (f := fun j => replace k p a s (k+j) j)
    (g := fun j => a (k+j) j) p (by
      intro j hj
      have := e j hj
      unfold flag at this
      split at this <;> omega)
  refine ⟨g.1, ?_⟩
  intro eq j hj
  have := g.2 eq j hj
  have h' := e j hj
  unfold flag at h'
  split at h' <;> omega

def expand (k p : Nat) (a : Exponents) : List Choice → Exponents
  | [] => a
  | s :: ss => expand k p (replace k p a s) ss

theorem expand_degrees {ss : List Choice} (h : Supply k p ss.length a)
    (hs : ∀ s ∈ ss, IsPerm p s) :
    (∀ i, row p (expand k p a ss) i = row p a i) ∧
    (∀ j, j < p → col (k+p) (expand k p a ss) j = col (k+p) a j) ∧
    diag k p (expand k p a ss) ≤ diag k p a ∧
    (diag k p (expand k p a ss) = diag k p a → ∀ s ∈ ss, Fixed p s) ∧
    ((∀ s ∈ ss, Fixed p s) → expand k p a ss = a) := by
  induction ss generalizing a with
  | nil => simp [expand]
  | cons s ss ih =>
    rw [List.length_cons] at h
    have h1 : Supply k p 1 a := fun j hj => Nat.le_trans (by omega) (h j hj)
    have h2 : Supply k p ss.length (replace k p a s) := by
      intro j hj
      have := h j hj
      rw [replace, ite_eq_left hj]
      simp only [flag, ↓reduceIte]
      omega
    have hp := hs s (by simp)
    obtain ⟨hr,hc,hd,he,hf⟩ := ih h2 (fun t ht => hs t (by simp [ht]))
    obtain ⟨hu,hv⟩ := replace_diag h1 s
    rw [expand]
    refine ⟨fun i => (hr i).trans (replace_row h1 hp i),
      fun j hj => (hc j hj).trans (replace_col h1 hp j hj), by omega, ?_, ?_⟩
    · intro eq t ht
      rcases List.mem_cons.mp ht with e|e
      · subst t; exact hv (by omega)
      · exact he (by omega) t e
    · intro hfix
      exact (hf (fun t ht => hfix t (by simp [ht]))).trans (fixed_eq h1 (hfix s (by simp)))

def minimum (k : Nat) (a : Exponents) : Nat → Nat
  | 0 => a k 0
  | t+1 => min (minimum k a t) (a (k+(t+1)) (t+1))

theorem minimum_spec (k : Nat) (a : Exponents) (t m : Nat) :
    m ≤ minimum k a t ↔ Supply k (t+1) m a := by
  induction t with
  | zero =>
    rw [minimum]
    constructor
    · intro h j hj
      have : j = 0 := by omega
      simpa [this] using h
    · exact fun h => h 0 (by omega)
  | succ t ih =>
    rw [minimum]
    constructor
    · intro h j hj
      by_cases e : j = t+1
      · subst j; omega
      · exact ih.mp (by omega) j (by omega)
    · intro h
      have := ih.mpr (fun j hj => h j (by omega))
      have := h (t+1) (by omega)
      omega

theorem triangular (k t : Nat) (a : Exponents) (ss : List Choice)
    (len : ss.length = minimum k a t) (hp : ∀ s ∈ ss, IsPerm (t+1) s) :
    (∀ i, row (t+1) (expand k (t+1) a ss) i = row (t+1) a i) ∧
    (∀ j, j < t+1 → col (k+(t+1)) (expand k (t+1) a ss) j = col (k+(t+1)) a j) ∧
    ((∀ s ∈ ss, Fixed (t+1) s) ∧ expand k (t+1) a ss = a ∨
      diag k (t+1) (expand k (t+1) a ss) < diag k (t+1) a) := by
  obtain ⟨hr,hc,hd,he,hf⟩ := expand_degrees ((minimum_spec k a t ss.length).mp (by omega)) hp
  refine ⟨hr,hc,?_⟩
  rcases Nat.eq_or_lt_of_le hd with eq|lt
  · exact Or.inl ⟨he eq,hf (he eq)⟩
  · exact Or.inr lt

theorem leading (k t : Nat) (a : Exponents) :
    let ss := List.replicate (minimum k a t) (id : Choice)
    (∀ s ∈ ss, IsPerm (t+1) s) ∧ expand k (t+1) a ss = a := by
  intro ss
  have h : ∀ s ∈ ss, s = id := fun _ hs => (List.mem_replicate.mp hs).2
  have hp : ∀ s ∈ ss, IsPerm (t+1) s := by
    intro s hs
    simp [IsPerm, h s hs]
  have len : ss.length = minimum k a t := List.length_replicate
  exact ⟨hp, (expand_degrees ((minimum_spec k a t ss.length).mp (by omega)) hp).2.2.2.2
    (fun s hs j _ => by rw [h s hs]; rfl)⟩

#check triangular
#print axioms minimum_spec
#print axioms triangular
#print axioms leading

end Frame
