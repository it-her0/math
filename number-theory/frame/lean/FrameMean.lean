import FrameCount

namespace Frame

def gain (n p : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => C n r ^ p + gain n p r

theorem layer (r j : Nat) (s : List Matrix) :
    (s.map (fun x => b r x - j)).sum =
      hit (b r) (j+1) s + (s.map (fun x => b r x - (j+1))).sum := by
  unfold hit
  induction s with
  | nil => simp
  | cons x s ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, decide_eq_true_eq]
    split <;> omega

theorem gain_eq (n r p : Nat) :
    ((matrices n r p).map (b r)).sum = gain n p r := by
  suffices ∀ t j : Nat, j+t = r →
      ((matrices n r p).map (fun x => b r x - j)).sum = gain n p t by
    simpa using this r 0 (by omega)
  intro t
  induction t with
  | zero =>
    intro j h
    have e : (fun x => b r x - j) = (fun _ => 0) := by
      funext x
      have := b_le r x
      omega
    rw [e, gain]
    generalize matrices n r p = s
    induction s <;> simp_all only [List.map_nil, List.sum_nil, List.map_cons,
      List.sum_cons, Nat.zero_add]
  | succ t ih =>
    intro j h
    rw [layer, matrix_hits _ _ _ _ (by omega), ih (j+1) (by omega), gain,
      show r-(j+1) = t by omega]

theorem C_mono (n r : Nat) : C n r ≤ C n (r+1) := by
  cases n with
  | zero => simp [C_zero]
  | succ n => rw [C_step]; omega

-- A discrete derivative bound for the product count.
theorem slope (n r p : Nat) :
    (r+1) * C n (r+1)^p ≤ (r+1) * C n r^p + p*n*C n (r+1)^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    let x := C n (r+1)
    let y := C n r
    have hm : y ≤ x := C_mono n r
    have e : (r+1)*x = (r+1+n)*y := C_mul n r
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      _ = (r+1) * x^p * x := by rw [Nat.mul_assoc]
      _ ≤ ((r+1)*y^p + p*n*x^p)*x := Nat.mul_le_mul_right x ih
      _ = (r+1)*(y^p*y) + p*n*(x^p*x) + n*(y^p*y) := by
        have := congrArg (fun z => y^p*z) e
        grind +ring
      _ ≤ (r+1)*(y^p*y) + p*n*(x^p*x) + n*(x^p*x) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left n (Nat.mul_le_mul
          (Nat.pow_le_pow_left hm p) hm)) _
      _ = (r+1)*(y^p*y) + (p+1)*n*(x^p*x) := by grind +ring

theorem discrete_bound (n p r : Nat) :
    r * C n r^p ≤ (p*n+1) * gain n p r + p*n*C n r^p := by
  induction r with
  | zero => simp
  | succ r ih =>
    have := slope n r p
    rw [gain]
    grind +ring

theorem average_bound (n p r : Nat) :
    r * (matrices n r p).length ≤ (p*n+1) * ((matrices n r p).map (b r)).sum +
      p*n*(matrices n r p).length := by
  rw [gain_eq, length_matrices]
  exact discrete_bound n p r

theorem mean_min (n p r : Nat) (hp : p ≤ n+1) (hr : 2*(n+1)^2 ≤ r) :
    r * (matrices n r p).length ≤ 2*(n+1)^2 * ((matrices n r p).map (b r)).sum := by
  have h := average_bound n p r
  have ha : p*n+1 ≤ (n+1)^2 := by
    have := Nat.mul_le_mul_right n hp
    grind +ring
  have hb := Nat.mul_le_mul_right ((matrices n r p).map (b r)).sum ha
  have hc : 2*(p*n) ≤ r := by omega
  have hd := Nat.mul_le_mul_right (matrices n r p).length hc
  grind +ring

#check average_bound
#check mean_min
#print axioms gain_eq
#print axioms average_bound
#print axioms mean_min

theorem cardinal_pos (n r p : Nat) : 0 < (matrices n r p).length := by
  rw [length_matrices]
  apply Nat.pow_pos
  induction r with
  | zero => rw [C_base]; decide
  | succ r ih => exact Nat.lt_of_lt_of_le ih (C_mono n r)

#print axioms cardinal_pos

end Frame
