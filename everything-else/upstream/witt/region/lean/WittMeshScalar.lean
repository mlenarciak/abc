import WittMeshSeparate
import WittMeshShift

/-! # Splitting the zeroth-coordinate power at the desired resolution -/

noncomputable section
namespace ABCHeight.WittArc.Mesh
open WittVector Finset
variable {k : Type*} [Field k] {p b L i j d h u : ℕ} [Fact p.Prime] [CharP k p] [Infinite k]

omit [Fact p.Prime] [CharP k p] [Infinite k] in
lemma Box.extend {L' : ℕ} {P : MP k} (H : Box L p u P) (hL : L ≤ L') :
    Box L' p u P := by
  intro e he
  refine ⟨?_,(H _ he).2⟩
  intro t ht
  exact lt_of_lt_of_le ((H _ he).1 t ht) hL

omit [Infinite k] in
lemma same_zero (Z T : WittVector p k) (he : Z+T+p*Z*T = 0) : (-T).coeff 0 = Z.coeff 0 := by
  have H := congrArg (constantCoeff : WittVector p k →+* k) he
  rw [map_add,map_add,map_mul,map_mul,map_natCast,CharP.cast_eq_zero,zero_mul,zero_mul,
    add_zero,map_zero] at H
  exact (map_neg (constantCoeff : WittVector p k →+* k) T).trans (eq_neg_of_add_eq_zero_left H).symm

def Scalar (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] (h u v : ℕ) : Prop :=
  ∃ A B : MP k, Box (h+1) p u A ∧ Box (h+1) p v B ∧
    ∀ Z T : WittVector p k, Z + T + p*Z*T = 0 →
      MvPolynomial.eval Z.coeff A - MvPolynomial.eval T.coeff B = Z.coeff 0 ^ (p^h)

lemma scalar (hd : d ≤ h) (hh : p^(h-d) ≤ d+1) (hij : i+j=p^(h-d)) :
    Scalar k p h (i*p^d) (j*p^d) := by
  obtain ⟨U,V,hU,hV,hUV⟩ := separate (k := k) (p := p) (L := d+1) (d := d) (hij.le.trans hh)
  refine ⟨_,_,(hU d).extend (Nat.succ_le_succ hd),(hV d).extend (Nat.succ_le_succ hd),?_⟩
  intro Z T he
  let A := readAt U Z.coeff
  let B := readAt V T.coeff
  have H (s : ℕ) (hs : s ≤ d) :
      (A-B).coeff s = (Z^i*(-T)^j * (p : WittVector p k)^d).coeff s :=
    congrArg (fun W : TruncatedWittVector p (d+1) k => W.coeff ⟨s,by omega⟩) (hUV Z T he)
  have hz : ∀ s < d, (A-B).coeff s = 0 := by
    intro s hs
    rw [H s hs.le]
    exact mul_pow_charP_coeff_zero _ hs
  change A.coeff d - B.coeff d = _
  rw [← sub_coeff_eq A B d (low_eq_of_sub_zero _ _ _ hz),H d le_rfl]
  have hw := mul_pow_charP_coeff_succ (Z^i*(-T)^j) (m := 0) (n := d)
  rw [zero_add] at hw
  have hc : (Z^i*(-T)^j).coeff 0 = Z.coeff 0^(i+j) := by
    change (constantCoeff : WittVector p k →+* k) (Z^i*(-T)^j) = _
    rw [map_mul,map_pow,map_pow]
    change Z.coeff 0^i * (-T).coeff 0^j = _
    rw [same_zero Z T he,pow_add]
  rw [hw,hc,← pow_mul,hij,← pow_add,Nat.sub_add_cancel hd]

end ABCHeight.WittArc.Mesh
