import Std

namespace Frame

-- Zero-based indices. J is written in increasing order, with p=t+1.
def Increasing (t : Nat) (J : Nat → Nat) := ∀ i, i < t → J i < J (i+1)

theorem spacing {t : Nat} {J : Nat → Nat} (h : Increasing t J) {i j : Nat}
    (hi : i ≤ j) (hj : j ≤ t) : J i + j ≤ J j + i := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i; omega
  | succ j ih =>
    by_cases e : i = j+1
    · subst i; omega
    · have := ih (by omega) (by omega)
      have := h j (by omega)
      omega

def weightSum (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | t+1 => weightSum f t + f (t+1)

theorem gap (k t : Nat) (J : Nat → Nat) (a : Nat → Int)
    (hk : 0 < k) (inc : Increasing t J) (last : J t ≤ k+t)
    (other : ∃ i, i ≤ t ∧ J i ≠ k+i)
    (sorted : ∀ i j, i ≤ j → j ≤ k+t → a i ≤ a j) :
    weightSum (fun i => a (J i)) t ≤
      weightSum (fun i => a (k+i)) t - (a k - a (k-1)) := by
  have bound : ∀ i, i ≤ t → J i ≤ k+i := by
    intro i hi
    have := spacing inc hi (Nat.le_refl _)
    omega
  have first : J 0 ≤ k-1 := by
    obtain ⟨i, hi, he⟩ := other
    have := spacing inc (Nat.zero_le _) hi
    have := bound i hi
    omega
  have h0 := sorted _ _ first (by omega)
  suffices ∀ j, j ≤ t → weightSum (fun i => a (J i)) j ≤
      weightSum (fun i => a (k+i)) j - (a k - a (k-1)) from this t (by omega)
  intro j
  induction j with
  | zero => intro; simp only [weightSum, Nat.add_zero]; omega
  | succ j ih =>
    intro hj
    have := ih (by omega)
    have := sorted _ _ (bound _ hj) (by omega)
    simp only [weightSum]
    omega

#check gap
#print axioms gap

end Frame
