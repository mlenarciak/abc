import WittMeshInputs

/-! # Inserting a scalar separation at any adjacent pair of grid points -/

noncomputable section
namespace ABCHeight.WittArc.Mesh
open WittVector Finset
variable {k : Type*} [Field k] {p b c h u v w y : ℕ} [Fact p.Prime]

def Piece (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] (h b u v : ℕ) : Prop :=
  ∃ Q R : MP k, Box (h+1) p u Q ∧ Box (h+1) p v R ∧
    Presents p Q R ∧ Visible h Q b 1

lemma as_presents {P Q : MP k} (H : OnInverse p P Q) : Presents p P Q := by
  intro U V hu hv he
  let Z := drop U
  let T := drop V
  have uh : 1 + verschiebung Z = U := by
    simpa only [hu, map_one] using split_W U
  have vh : 1 + verschiebung T = V := by
    simpa only [hv, map_one] using split_W V
  have hz : Z + T + (p : WittVector p k)*Z*T = 0 := by
    apply verschiebung_injective p k
    apply add_left_cancel (a := 1)
    rw [← principal_mul, uh, vh, map_zero, add_zero, he]
  exact H Z T hz

variable [CharP k p] [Infinite k] {a : ℕ}

lemma Scalar.insert (hc : Scalar k p (a+b+1) u v) :
    Piece k p (a+b+1) 1 ((b+1)*p^(a+b+1)+u) ((a+1)*p^(a+b+1)+v) := by
  obtain ⟨A,B,hA,hB,hAB⟩ := hc
  obtain ⟨C,hC,hc⟩ := read_scalar (p := p) (k := k) (a+b+1)
  obtain ⟨U,hU,hu⟩ := read_low (p := p) (k := k) a b
  obtain ⟨Q,hQ,hvis,hq⟩ := read_ahead (p := p) (k := k) a b
  let P := point p (a+b+1) k
  let X := (left b P).coeff (a+b)
  let Y := (right a b P).coeff (a+b)
  have hX : Box (a+b+1) p ((b+1)*p^(a+b)) X := point_small.left b _
  have hY : Box (a+b+1) p ((a+1)*p^(a+b)) Y := point_small.right a b _
  let R := (right a b (point p (a+b+2) k)).coeff (a+b+1)
  have hR : Box (a+b+2) p ((a+1)*p^(a+b+1)) R := point_small.right a b _
  have hUC : Box (a+b+2) p ((a+1)*p^(a+b+1)) (U^p*C) := by
    rw [add_mul,one_mul]
    exact hU.lift_power.mul hC
  refine ⟨Q-X^p*A,R-Y^p*B-U^p*C,(hQ.mono (Nat.le_add_right _ _)).sub (hX.lift_power.mul hA),
    ((hR.mono (Nat.le_add_right _ _)).sub (hY.lift_power.mul hB)).sub
       (hUC.mono (Nat.le_add_right _ _)),as_presents ?_,?_⟩
  · intro Z T he
    have H := sewn Z T he a b
    rw [sub_pow_char] at H
    rw [map_sub,map_sub,map_sub,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,
      hq,hu,hc Z T he]
    unfold X Y R P
    rw [read_left,read_right,read_right_at a b _ (by omega),split_coeff Z T he a b]
    rw [← hAB Z T he] at H ⊢
    linear_combination H
  · intro t
    have hh : MvPolynomial.eval (axis (a+b+1) t) X = 0 := hX.axis_next (split_visible a b) t
    rw [map_sub,map_mul,map_pow,hh,zero_pow (Fact.out : p.Prime).ne_zero,
      zero_mul,sub_zero,hvis]

end ABCHeight.WittArc.Mesh
