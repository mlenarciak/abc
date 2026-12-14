import WittMeshScalar

/-! # The low correction and the side conditions at the top axis -/

noncomputable section
namespace ABCHeight.WittArc.Mesh
open WittVector Finset
variable {k : Type*} [Field k] {p a b L i j d h u : ℕ} [Fact p.Prime] [CharP k p] [Infinite k]

lemma read_low (a b : ℕ) :
    ∃ C : MP k, Box (a+b+1) p (a*p^(a+b)) C ∧
      ∀ T : WittVector p k, MvPolynomial.eval T.coeff C = (low a b T).coeff (a+b) := by
  cases a with
  | zero =>
    refine ⟨0,Box.zero _ _,?_⟩
    intro T
    rw [zero_add,map_zero,low,coeff_init,ite_eq_right (lt_irrefl _)]
  | succ a =>
    have H := (point_small (p := p) (L := (a+1)+b+1) (k := k)).right a b ((a+1)+b)
    refine ⟨_,H,?_⟩
    intro T
    rw [read_right_at a b _ (by omega),low]

omit [Fact p.Prime] [CharP k p] [Infinite k] in
lemma Box.axis_next {Q : MP k} (H : Box (h+1) p u Q) (G : Visible h Q 1 1)
    (t : k) : MvPolynomial.eval (axis (h+1) t) Q = 0 := by
  have hh : cut (h+1) (axis (h+1) t) = cut (h+1) (axis h (0:k)) := by
    funext j
    simp only [cut,axis]
    split_ifs <;> first | rfl | omega
  rw [← H.at_cut,hh,H.at_cut,G,pow_one,mul_zero]

omit [Fact p.Prime] [CharP k p] [Infinite k] in
lemma Box.lift_power {Q : MP k} (H : Box (h+1) p (i*p^h) Q) :
    Box (h+2) p (i*p^(h+1)) (Q^p) := by
  simpa only [pow_succ,mul_assoc] using (H.pow p).extend (Nat.le_succ (h+1))

omit [Infinite k] in
lemma read_scalar (h : ℕ) :
    ∃ C : MP k, Box (h+1) p (p^h) C ∧
      ∀ Z T : WittVector p k, Z + T + p*Z*T = 0 →
        MvPolynomial.eval T.coeff C = Z.coeff 0 ^ (p^h) := by
  have H := Mesh.Box.var (k := k) p (Nat.succ_pos h)
  rw [pow_zero] at H
  have hb : Box (h+1) p 1 (-MvPolynomial.X 0 : MP k) := by
    simpa only [zero_sub] using (Box.zero p _).sub H
  have hc := hb.pow (p^h)
  rw [one_mul] at hc
  refine ⟨_,hc,?_⟩
  intro Z T he
  rw [map_pow,map_neg,MvPolynomial.eval_X,← same_zero Z T he,
    show (-T).coeff 0 = -T.coeff 0 from map_neg (constantCoeff : WittVector p k →+* k) T]

lemma read_ahead (a b : ℕ) :
    ∃ Q : MP k, Box (a+b+2) p ((b+1)*p^(a+b+1)) Q ∧
        Visible (a+b+1) Q 1 1 ∧ ∀ Z : WittVector p k,
          MvPolynomial.eval Z.coeff Q = (left b Z).coeff (a+b+1) := by
  rw [show a+b+2=a+b+1+1 by omega,show a+b+1=a+1+b by omega]
  exact ⟨_,(point_small (p := p) (L := a+1+b+1) (k := k)).left b (a+1+b),
    split_visible (a+1) b, read_left (a+1) b⟩

end ABCHeight.WittArc.Mesh
