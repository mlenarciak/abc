import WittTopMotion

/-! # Finite differences of a highest coefficient at one lower coordinate -/

noncomputable section
namespace ABCHeight.WittArc.TopTerm

open MvPolynomial WittVector Mesh
variable {k : Type*} [Field k] {p b j h n m : ℕ} {P Q R : MP k}
    [Fact p.Prime] [CharP k p] [Infinite k]

def Local (j : ℕ) (Q : MP k) : Prop :=
  ∀ v w : ℕ → k, (∀ i < j, v i = w i) → eval v Q = eval w Q

def Varies (j n : ℕ) (Q : MP k) : Prop :=
  ∀ v, (axis j Q v).natDegree ≤ n

def Admissible (k : Type*) [Field k] (p : ℕ) [Fact p.Prime]
    (h b n m : ℕ) (P : MP k) : Prop :=
  Box (h+1) p n P ∧ (∃ R : MP k, Box (h+1) p m R ∧ OnInverse p P R) ∧
    (∀ e ∈ P.support, e h ≤ b) ∧ ∃ v, eval v (slice h b P) ≠ 0

omit [Fact p.Prime] [CharP k p] [Infinite k] in
lemma slice_local (H : Box (h+1) p n P) (b : ℕ) : Local h (slice h b P) := by
  intro v w hlow
  rw [slice,eval_comp,eval_comp]
  apply eval_same (h := h+1)
    (fun e he => (H _ ((piece_mem _).mp he).1).1)
  intro i hi
  by_cases he : i=h
  · simp [he]
  · simp [he,hlow i (by omega)]

omit [Infinite k] in
lemma inverse_move (D : WittVector p k) : ∃ E, move D E = 0 := by
  let W := -WittVector.frobenius D
  have hh : B W * (1+p*D) = 1 := by
    have H := B_mul W
    unfold W at H
    rw [map_neg,sub_neg_eq_add,verschiebung_frobenius,mul_comm D] at H
    exact H
  refine ⟨-D*B W,?_⟩
  unfold move
  linear_combination -D * hh

lemma Admissible.difference (H : Admissible k p h b n m P)
    (D : WittVector p k)
    (hv : ∃ v, eval (move D (WittVector.mk p v)).coeff (slice h b P) ≠
      eval v (slice h b P)) :
    Admissible k p h b n m (act (h+1) D P - P) := by
  obtain ⟨hP,⟨R,hR,he⟩,hb,_⟩ := H
  refine ⟨(act_box hP D).sub hP,?_,?_,?_⟩
  · obtain ⟨E,hE⟩ := inverse_move D
    refine ⟨_,(act_box hR E).sub hR,?_⟩
    intro Z T h
    rw [map_sub,map_sub,act_inverse hP hR he hE Z T h,he Z T h]
  · apply axis_forces_le
    intro v
    rw [axis_sub,act_axis hP]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_taylor]
      exact axis_bound hb _
    · exact axis_bound hb _
  · obtain ⟨v,hv⟩ := hv
    refine ⟨v,?_⟩
    rw [← axis_coeff,axis_sub,Polynomial.coeff_sub,axis_coeff,axis_coeff,
      move_slice hP D v hb]
    exact sub_ne_zero.mpr hv

lemma Admissible.slot_eval (H : Admissible k p h b n m P)
    (hl : Local (j+1) (slice h b P)) (t : k) (v : ℕ → k) :
    eval v (slice h b (act (h+1) (singleSlot p j t) P - P)) =
      eval (update v j (v j+t)) (slice h b P) - eval v (slice h b P) := by
  rw [← axis_coeff,axis_sub,Polynomial.coeff_sub,axis_coeff,axis_coeff,
    move_slice H.1 _ _ H.2.2.1,hl _ _ (move_slot v j t)]

lemma Admissible.slot_axis (H : Admissible k p h b n m P)
    (hl : Local (j+1) (slice h b P)) (t : k) (v : ℕ → k) :
    axis j (slice h b (act (h+1) (singleSlot p j t) P - P)) v =
      Polynomial.taylor t (axis j (slice h b P) v) - axis j (slice h b P) v := by
  apply Polynomial.funext
  intro x
  rw [axis_eval,H.slot_eval hl,Polynomial.eval_sub,Polynomial.taylor_apply,
    Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,
    axis_eval,axis_eval]
  congr 3
  funext i
  by_cases hi : i=j <;> simp [update,hi]

end ABCHeight.WittArc.TopTerm
