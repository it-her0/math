import Std

namespace Frame

-- For enumeration, place the distinguished entry of each column first.
abbrev Column := List Nat
abbrev Matrix := List Column

def inc : Column → Column
  | [] => []
  | a :: xs => (a+1) :: xs

def columns : Nat → Nat → List Column
  | 0, r => [[r]]
  | n+1, 0 => [List.replicate (n+2) 0]
  | n+1, r+1 => (columns n (r+1)).map (0 :: ·) ++ (columns (n+1) r).map inc
termination_by n r => n+r

theorem zero_column (n : Nat) : columns n 0 = [List.replicate (n+1) 0] := by
  cases n <;> rw [columns] <;> rfl

theorem mem_columns (n r : Nat) (x : Column) :
    x ∈ columns n r ↔ x.length = n+1 ∧ x.sum = r := by
  induction n generalizing r x with
  | zero =>
    rw [columns]
    match x with
    | [] => simp
    | [_] => simp
    | _::_::_ => simp
  | succ n outer =>
    induction r generalizing x with
    | zero =>
      rw [zero_column, List.mem_singleton]
      constructor
      · rintro rfl
        simp
      · rintro ⟨e, h⟩
        rw [← e]
        apply List.eq_replicate_of_mem
        intro a ha
        have : a ≤ x.sum := by
          clear e h
          induction x with
          | nil => simp at ha
          | cons b x ih =>
            simp only [List.mem_cons] at ha
            rw [List.sum_cons]
            rcases ha with h|h
            · omega
            · have := ih h; omega
        omega
    | succ r ih =>
      rw [columns, List.mem_append]
      simp only [List.mem_map, outer, ih]
      constructor
      · rintro (⟨u, ⟨hu, h⟩, rfl⟩|⟨u, ⟨hu, h⟩, rfl⟩)
        · simp [hu,h]
        · cases u with
          | nil => simp at hu
          | cons a u =>
            simp only [List.length_cons, List.sum_cons, inc] at *
            omega
      · rintro ⟨e,h⟩
        match x with
        | [] => simp at e
        | 0::u => exact Or.inl ⟨u, ⟨by simpa using e, by simpa using h⟩, rfl⟩
        | (a+1)::u =>
          refine Or.inr ⟨a::u, ⟨e, ?_⟩, rfl⟩
          simp only [List.sum_cons] at *
          omega

theorem nodup_map {α β : Type} (f : α → β) (hf : ∀ x y, f x = f y → x = y)
    (s : List α) (hs : s.Nodup) : (s.map f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun h e => h (hf _ _ e)) hs

theorem columns_nodup (n r : Nat) : (columns n r).Nodup := by
  induction n generalizing r with
  | zero => simp [columns]
  | succ n outer =>
    induction r with
    | zero => simp [zero_column]
    | succ r ih =>
      rw [columns, List.nodup_append]
      refine ⟨nodup_map _ (by simp) _ (outer _), nodup_map _ ?_ _ ih, ?_⟩
      · intro x y h
        cases x <;> cases y <;> simp [inc] at h ⊢ <;> exact h
      · intro x hx y hy e
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
        cases v <;> simp [inc] at e

def matrices (n r : Nat) : Nat → List Matrix
  | 0 => [[]]
  | p+1 => (columns n r).flatMap fun c => (matrices n r p).map (c :: ·)

theorem mem_matrices (n r p : Nat) (s : Matrix) :
    s ∈ matrices n r p ↔ s.length = p ∧ ∀ c ∈ s, c.length = n+1 ∧ c.sum = r := by
  induction p generalizing s with
  | zero => cases s <;> simp [matrices]
  | succ p ih =>
    rw [matrices]
    cases s with
    | nil => simp
    | cons c s =>
      simp [List.mem_flatMap, mem_columns, ih]
      exact and_left_comm

theorem matrices_nodup (n r p : Nat) : (matrices n r p).Nodup := by
  induction p with
  | zero => simp [matrices]
  | succ p ih =>
    rw [matrices]
    have h := columns_nodup n r
    generalize columns n r = s at h ⊢
    induction s with
    | nil => simp
    | cons c s hs =>
      rw [List.nodup_cons] at h
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨nodup_map _ (by simp) _ ih, hs h.2, ?_⟩
      intro x hx y hy e
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨d, hd, hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
      exact h.1 ((List.cons.inj e).1 ▸ hd)

def C (n r : Nat) := (columns n r).length

theorem C_zero (r : Nat) : C 0 r = 1 := by simp [C, columns]

theorem C_step (n r : Nat) : C (n+1) (r+1) = C n (r+1) + C (n+1) r := by
  simp only [C, columns, List.length_append, List.length_map]

theorem C_base (n : Nat) : C n 0 = 1 := by simp [C, zero_column]

theorem C_mul (n r : Nat) :
    (r+1) * C n (r+1) = (r+1+n) * C n r := by
  induction n generalizing r with
  | zero => simp [C_zero]
  | succ n outer =>
    induction r with
    | zero =>
      rw [C_step, C_base]
      have h := outer 0
      rw [C_base] at h
      grind +ring
    | succ r ih =>
      rw [C_step n (r+1)]
      have h := outer (r+1)
      have g := C_step n r
      grind +ring

def b (r : Nat) : Matrix → Nat
  | [] => r
  | c :: s => min (c.headD 0) (b r s)

theorem b_le (r : Nat) (s : Matrix) : b r s ≤ r := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons c s ih => rw [b]; omega

def hit {α : Type} (f : α → Nat) (j : Nat) (s : List α) :=
  s.countP (fun x => j ≤ f x)

theorem hit_zero {α : Type} (f : α → Nat) (s : List α) : hit f 0 s = s.length := by
  simp [hit]

theorem column_hits (n r j : Nat) (hj : j ≤ r) :
    hit (fun c : Column => c.headD 0) j (columns n r) = C n (r-j) := by
  induction j generalizing r with
  | zero => rw [hit_zero, Nat.sub_zero]; rfl
  | succ j ih =>
    cases r with
    | zero => omega
    | succ r =>
      cases n with
      | zero => simp [hit, columns, C_zero, Nat.le_of_succ_le_succ hj]
      | succ n =>
        rw [columns, Nat.succ_sub_succ, ← ih r (by omega)]
        unfold hit
        rw [List.countP_append, List.countP_map, List.countP_map]
        simp only [Function.comp_def, List.headD_cons]
        have aux : ∀ t : List Column, (∀ c ∈ t, c ≠ []) →
            t.countP (fun c => decide (j+1 ≤ (inc c).headD 0)) =
            t.countP (fun c => decide (j ≤ c.headD 0)) := by
          intro t
          induction t with
          | nil => simp
          | cons c t h =>
            intro ht
            have hc := ht c (by simp)
            rw [List.countP_cons, List.countP_cons, h (fun x hx => ht x (by simp [hx]))]
            cases c <;> simp_all [inc]
        rw [aux _ (by intro c hc; rw [mem_columns] at hc; intro e; simp [e] at hc)]
        simp

theorem matrix_hits (n r p j : Nat) (hj : j ≤ r) :
    hit (b r) j (matrices n r p) = C n (r-j)^p := by
  induction p with
  | zero => simp [matrices, hit, b, hj]
  | succ p ih =>
    rw [matrices, Nat.pow_succ, ← ih, ← column_hits n r j hj]
    generalize columns n r = cols
    induction cols with
    | nil => simp [hit]
    | cons c cs h =>
      unfold hit at *
      rw [List.flatMap_cons, List.countP_append, List.countP_map, h, List.countP_cons]
      by_cases hc : j ≤ c.headD 0
      · have hh : ∀ t, (j ≤ min (c.headD 0) t) ↔ j ≤ t := by intro; omega
        simp only [Function.comp_def, b, hh, hc, decide_true, ite_true, Nat.mul_add, Nat.mul_one]
        exact Nat.add_comm _ _
      · have hh : ∀ t, ¬ (j ≤ min (c.headD 0) t) := by intro; omega
        simp only [Function.comp_def, b, hh, hc, decide_false, Bool.false_eq_true, ite_false]
        simp

theorem length_matrices (n r p : Nat) : (matrices n r p).length = C n r ^ p := by
  simpa only [hit_zero, Nat.sub_zero] using matrix_hits n r p 0 (Nat.zero_le _)

#print axioms mem_matrices
#print axioms matrices_nodup
#print axioms matrix_hits

end Frame
