import WittMeshAxis

/-! # Products of split Witt coordinates -/

noncomputable section
namespace ABCHeight.WittArc.Mesh
open WittVector Finset
variable {k : Type*} [Field k] {p b c h u v w y : ℕ} [Fact p.Prime]

def Block (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] (h b u v : ℕ) : Prop :=
  ∃ Q R : MP k, Box (h+1) p (u*p^h) Q ∧ Box (h+1) p (v*p^h) R ∧
    Presents p Q R ∧ Visible h Q b 1

lemma Block.mul (H : Block k p h b u v) (G : Block k p h c w y) :
    Block k p h (b+c) (u+w) (v+y) := by
  obtain ⟨Q,R,hQ,hR,he,ht⟩ := H
  obtain ⟨S,T,hS,hT,he',ht'⟩ := G
  refine ⟨Q*S,R*T,?_,?_,?_,?_⟩
  · rw [add_mul]
    exact hQ.mul hS
  · rw [add_mul]
    exact hR.mul hT
  · intro U V hu hv hp
    rw [map_mul,map_mul,he U V hu hv hp,he' U V hu hv hp]
  · intro t
    rw [map_mul,ht,ht',pow_add,one_mul,one_mul,one_mul]

lemma Block.one : Block k p h 0 0 0 := by
  refine ⟨1,1,?_,?_,?_,?_⟩
  · rw [zero_mul]; exact Box.one _
  · rw [zero_mul]; exact Box.one _
  · intro U V hu hv hp
    rw [map_one,map_one]
  · intro t
    rw [map_one,pow_zero,one_mul]

variable [CharP k p] [Infinite k]

lemma Block.single (a b : ℕ) : Block k p (a+b) 1 (b+1) (a+1) := by
  refine ⟨_,_,(point_small (p := p) (L := a+b+1) (k := k)).left b (a+b),
    (point_small (p := p) (L := a+b+1) (k := k)).right a b (a+b),?_,split_visible a b⟩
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
  change MvPolynomial.eval Z.coeff _ = MvPolynomial.eval T.coeff _
  rw [read_left,read_right,split_coeff Z T hz]

lemma build (H : u+v = h*b) : Block k p h b (b+u) (b+v) := by
  induction b generalizing u v with
  | zero =>
    rw [mul_zero] at H
    rw [show u = 0 by omega,show v = 0 by omega]
    exact Block.one
  | succ b ih =>
    rw [Nat.mul_succ] at H
    let j := min h u
    let i := h-j
    have hi : i+j=h := by unfold i j; omega
    have hu : j ≤ u := by unfold j; omega
    have hv : i ≤ v := by unfold i j; omega
    have B : Block k p h 1 (j+1) (i+1) := hi ▸ Block.single i j
    have W := ih (u := u-j) (v := v-i) (by omega)
    rw [show b.succ+u = b+(u-j)+(j+1) by omega,
      show b.succ+v = b+(v-i)+(i+1) by omega]
    exact W.mul B

end ABCHeight.WittArc.Mesh
