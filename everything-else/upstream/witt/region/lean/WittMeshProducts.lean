import WittMeshInsert

/-! # Products of adjacent fine intervals -/

noncomputable section
namespace ABCHeight.WittArc.Mesh
open WittVector Finset
variable {k : Type*} [Field k] {p b c h u v w y : ℕ} [Fact p.Prime]

lemma Piece.mul (H : Piece k p h b u v) (G : Piece k p h c w y) :
    Piece k p h (b+c) (u+w) (v+y) := by
  obtain ⟨Q,R,hQ,hR,he,ht⟩ := H
  obtain ⟨S,T,hS,hT,he',ht'⟩ := G
  refine ⟨Q*S,R*T,?_,?_,?_,?_⟩
  · exact hQ.mul hS
  · exact hR.mul hT
  · intro U V hu hv hp
    rw [map_mul,map_mul,he U V hu hv hp,he' U V hu hv hp]
  · intro t
    rw [map_mul,ht,ht',pow_add,one_mul,one_mul,one_mul]

lemma Piece.one : Piece k p h 0 0 0 := by
  refine ⟨1,1,?_,?_,?_,?_⟩
  · exact Box.one _
  · exact Box.one _
  · intro U V hu hv hp
    rw [map_one,map_one]
  · intro t
    rw [map_one,pow_zero,one_mul]

variable [CharP k p] [Infinite k]

variable {d q : ℕ}

lemma unit_interval (hd : d ≤ h) (hh : p^(h-d) ≤ d+1)
    (huv : u+v = h*p^(h-d)) :
    Piece k p h 1 (p^h+u*p^d) (p^h+v*p^d) := by
  let m := p^(h-d)
  have hm : 0 < m := pow_pos (Fact.out : p.Prime).pos _
  have hx : m*p^d = p^h := by
    unfold m
    rw [← pow_add,Nat.sub_add_cancel hd]
  change u+v = h*m at huv
  by_cases hv : v=0
  · have hu : u=h*m := by omega
    rw [hu,hv,zero_mul,add_zero,mul_assoc,hx,add_comm,← Nat.succ_mul]
    have H := Block.single (k := k) (p := p) 0 h
    rw [zero_add] at H
    simpa only [Block,Piece,zero_add,one_mul] using H
  let b := u/m
  have hb : b < h := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  let a := h-b-1
  have hs : h=a+b+1 := by unfold a; omega
  let i := u%m
  let j := m-i
  have hi : i < m := Nat.mod_lt _ hm
  have hj : i+j=m := by unfold j; omega
  have hu : u=i+b*m := by
    dsimp only [b,i]
    rw [mul_comm,Nat.mod_add_div]
  have hw : v=j+a*m := by
    have H : h*m = a*m+b*m+m := by rw [hs,add_mul,add_mul,one_mul]
    omega
  have H := scalar (k := k) hd hh hj
  have G : Piece k p h 1 ((b+1)*p^h+i*p^d) ((a+1)*p^h+j*p^d) := by
    rw [hs] at H ⊢
    exact H.insert
  rw [hu,hw,add_mul i,add_mul j,mul_assoc b,mul_assoc a,hx]
  rw [add_mul b,add_mul a,one_mul] at G
  convert G using 1 <;> omega

lemma many (hd : d ≤ h) (hh : p^(h-d) ≤ d+1)
    (huv : u+v = h*p^(h-d)*b) :
    Piece k p h b (p^h*b+u*p^d) (p^h*b+v*p^d) := by
  induction b generalizing u v with
  | zero =>
    rw [mul_zero] at huv
    rw [show u = 0 by omega,show v = 0 by omega,mul_zero,zero_mul,add_zero]
    exact Piece.one
  | succ b ih =>
    rw [Nat.mul_succ] at huv
    let j := min (h*p^(h-d)) u
    let i := h*p^(h-d)-j
    have hi : j+i=h*p^(h-d) := by unfold i j; omega
    have hu : j ≤ u := by unfold j; omega
    have hv : i ≤ v := by unfold i j; omega
    have B := unit_interval (k := k) hd hh hi
    have W := ih (u := u-j) (v := v-i) (by omega)
    have G := W.mul B
    have he (z w : ℕ) (hw : w ≤ z) :
        p^h*b+(z-w)*p^d+(p^h+w*p^d)=p^h*b.succ+z*p^d := by
      rw [Nat.mul_succ,Nat.sub_mul]
      have := Nat.mul_le_mul_right (p^d) hw
      omega
    rw [he u j hu,he v i hv] at G
    exact G

end ABCHeight.WittArc.Mesh
