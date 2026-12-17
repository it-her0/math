import FrameMean
import FrameExpansion

namespace Frame

-- Swap row 0 with the distinguished row of an individual column.
def swapRow (d i : Nat) := if i = d then 0 else if i = 0 then d else i

theorem swap_twice (d i : Nat) : swapRow d (swapRow d i) = i := by
  by_cases h : i = d
  · subst i; simp [swapRow]
  · by_cases g : i = 0
    · subst i; simp [swapRow,h]
    · simp [swapRow,h,g]

theorem swap_inside {n d i : Nat} (hd : d < n) (hi : i < n) : swapRow d i < n := by
  unfold swapRow; split
  · omega
  · split <;> omega

def decode (k : Nat) (s : Matrix) : Exponents := fun i j =>
  (s.getD j []).getD (swapRow (k+j) i) 0

theorem decode_diag (k : Nat) (s : Matrix) (j : Nat) :
    decode k s (k+j) j = (s.getD j []).headD 0 := by
  unfold decode
  simp only [swapRow, ↓reduceIte]
  cases s.getD j [] <;> rfl

theorem b_spec (m r : Nat) (s : Matrix) :
    m ≤ b r s ↔ m ≤ r ∧ ∀ j, j < s.length → m ≤ (s.getD j []).headD 0 := by
  induction s with
  | nil => simp [b]
  | cons c s ih =>
    rw [b, List.length_cons]
    constructor
    · intro h
      obtain ⟨hr, hh⟩ := ih.mp (by omega)
      refine ⟨hr, ?_⟩
      intro j hj
      cases j with
      | zero => change m ≤ c.headD 0; omega
      | succ j => rw [List.getD_cons_succ]; exact hh j (by omega)
    · rintro ⟨hr,hh⟩
      have hc : m ≤ c.headD 0 := hh 0 (by omega)
      have := ih.mpr ⟨hr,fun j hj => hh (j+1) (by omega)⟩
      omega

theorem decode_min {k t r : Nat} {s : Matrix}
    (hs : s ∈ matrices (k+t) r (t+1)) : minimum k (decode k s) t = b r s := by
  obtain ⟨hl,hc⟩ := (mem_matrices _ _ _ _).mp hs
  have bound : minimum k (decode k s) t ≤ r := by
    have h := (minimum_spec k (decode k s) t _).mp (Nat.le_refl _) 0 (by omega)
    rw [decode_diag] at h
    cases s with
    | nil => simp at hl
    | cons c cs =>
      change minimum k (decode k (c::cs)) t ≤ c.headD 0 at h
      have eq := (hc c (by simp)).2
      cases c <;> simp only [List.headD_cons, List.sum_cons, List.headD_nil] at * <;> omega
  apply Nat.le_antisymm
  · rw [b_spec]
    refine ⟨bound, ?_⟩
    intro j hj
    rw [← decode_diag k]
    exact (minimum_spec _ _ _ _).mp (Nat.le_refl _) j (by omega)
  · rw [minimum_spec]
    intro j hj
    rw [decode_diag]
    exact ((b_spec _ _ _).mp (Nat.le_refl _)).2 j (by omega)

theorem mean_diag (k t r : Nat) (hr : 2*(k+t+1)^2 ≤ r) :
    let ms := matrices (k+t) r (t+1)
    r * ms.length ≤ 2*(k+t+1)^2 *
      (ms.map fun s => minimum k (decode k s) t).sum := by
  intro ms
  have h : (ms.map fun s => minimum k (decode k s) t) = ms.map (b r) :=
    List.map_congr_left (fun _ hs => decode_min hs)
  rw [h]
  exact mean_min (k+t) (t+1) r (by omega) hr

#check mean_diag
#print axioms decode_min
#print axioms mean_diag

end Frame
