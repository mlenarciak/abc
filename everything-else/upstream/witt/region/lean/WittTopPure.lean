import WittTopMinimize

/-! # A single highest monomial, isolated at its own weight -/

noncomputable section
namespace ABCHeight.WittArc.TopTerm

open MvPolynomial Finset Mesh
variable {k : Type*} [Field k] {p b h n m : ℕ} {P Q : MP k}
    [Fact p.Prime] [CharP k p] [Infinite k]

def Pure (h b : ℕ) (Q : MP k) : Prop :=
  Finsupp.single h b ∈ Q.support ∧
  ∀ e ∈ Q.support, b ≤ e h → e = Finsupp.single h b

omit [CharP k p] in
lemma pure_of_constant (H : Admissible k p h b n m P) (hl : Local 0 (slice h b P)) :
    Pure h b P := by
  obtain ⟨v,hv⟩ := H.2.2.2
  let c := eval v (slice h b P)
  have he : piece h b P = monomial (Finsupp.single h b) c := by
    apply MvPolynomial.funext
    intro w
    rw [piece_eval,axis_coeff,hl w v (by simp)]
    have he : monomial (Finsupp.single h b) c = C c * X h ^ b := by
      rw [X_pow_eq_monomial,C_mul_monomial,mul_one]
    rw [he,map_mul,eval_C,map_pow,eval_X]
  have hc : (piece h b P).support = {Finsupp.single h b} := by
    classical
    rw [he,support_monomial]
    exact ite_eq_right hv
  refine ⟨((piece_mem (P := P) (h := h) (b := b) _).mp ?_).1,?_⟩
  · rw [hc]; exact mem_singleton_self _
  · intro e he hb
    have hu := (piece_mem (P := P) (h := h) (b := b) _).mpr
      ⟨he,le_antisymm (H.2.2.1 _ he) hb⟩
    rwa [hc,mem_singleton] at hu

lemma isolate {z : Exp} (hP : Box (h+1) p n P)
    (hO : Opposite p (weights p P) (chart p h P) m)
    (hz : z ∈ P.support) (hc : ∀ e ∈ P.support, e h ≤ z h) :
    ∃ Q R : MP k, Box (h+1) p n Q ∧ Box (h+1) p m R ∧
      OnInverse p Q R ∧ Pure h (z h) Q := by
  obtain ⟨v,hv⟩ := axis_forces (h := h) hz
  rw [axis_coeff] at hv
  have ha : Admissible k p h (z h) n m P :=
    ⟨hP,opposite_box (fun _ hw => (hP _ hw).1) hO,hc,v,hv⟩
  obtain ⟨Q,hQ,hL⟩ := normalize ha
  obtain ⟨R,hR,he⟩ := hQ.2.1
  exact ⟨Q,R,hQ.1,hR,he,pure_of_constant hQ hL⟩

end ABCHeight.WittArc.TopTerm
