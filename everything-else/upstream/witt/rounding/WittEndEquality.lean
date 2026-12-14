import WittEndGrid

/-!
# Rigidity of the selected face at the endpoint
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial Filter

variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {I : Finset ℕ} {f : ℕ → MP k} {n m N i : ℕ} {d : Exp}

theorem endpoint_equality_at (hn : ∀ i ∈ I, i ≤ n) (hm : Opposite p I f m)
    (hN : endSize p I f N) (hl : Leading p N I f i d)
    (he : Index p i d + i = n + m + p * tailWt p d) :
    ∃ a b, d 0 = a+b ∧ n ∈ I ∧ n = i+p*a ∧ m = i+p*b ∧
      endPoly p N I f i d = X^i * (C ((f i).coeff d) * (1+X^p)^b) := by
  obtain ⟨a,b,hd,hi,ha,hb,Q,hQ⟩ := endpoint_split_at hn hm hN hl
  rw [Index,end_wt_split,hd,mul_add,mul_add] at he
  have hn' : n = i+p*a := by omega
  have hm' : m = i+p*b := by omega
  have hdeg := hl.endPoly_upper hm hN
  have hne := hl.endPoly_ne
  rw [hQ] at hdeg hne
  have H := mul_ne_zero_iff.mp hne
  rw [natDegree_mul H.1 H.2, endFactor_degree] at hdeg
  have heq : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  rw [heq,mul_assoc,mul_comm ((1+X^p)^b)] at hQ
  have Hc := hl.endPoly_coeff
  rw [hQ,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero] at Hc
  simp [zero_pow (Fact.out : p.Prime).pos.ne'] at Hc
  rw [Hc] at hQ
  exact ⟨a,b,hd,hn'.symm ▸ hi,hn',hm',hQ⟩

end ABCHeight.WittArc
