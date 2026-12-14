import WittArcTailAxis
import WittEndFace

/-! # Reading off a single coefficient at the two simultaneous leading degrees -/

noncomputable section

namespace ABCHeight.WittArc

open Polynomial Filter

variable {k : Type*} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    {I : Finset ℕ} {f : ℕ → MP k} {N i m : ℕ} {d : Exp}

def tailSize (p : ℕ) [Fact p.Prime] [CharP k p] (I : Finset ℕ) (f : ℕ → MP k)
    (N : ℕ) : Prop :=
  ∀ i ∈ I, ∀ e ∈ (f i).support, ∀ j ∈ e.support, (universalB p k j).totalDegree < N

theorem tailSize_eventually (p : ℕ) [Fact p.Prime] [CharP k p] (I : Finset ℕ)
    (f : ℕ → MP k) : ∀ᶠ N in atTop, tailSize p I f N := by
  unfold tailSize
  exact (eventually_all_finset _).mpr fun _ _ => (eventually_all_finset _).mpr
    fun _ _ => (eventually_all_finset _).mpr fun _ _ => eventually_gt_atTop _

theorem arcPower_sum (p N : ℕ) (e : Exp) :
    (e.sum fun j l => p^2 * tailPower N j * l) = p^2 * tailWt N e := by
  rw [← tailPower_sum, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  simp only [mul_assoc]

theorem arcLead_prod (p : ℕ) (e : Exp) (z : k) :
    (∏ j ∈ e.support, (z^(p * tailPower p j)) ^ e j) = z^(p * tailWt p e) := by
  rw [← tailPower_sum, Finsupp.sum, Finset.mul_sum]
  simp_rw [← pow_mul, mul_assoc]
  exact Finset.prod_pow_eq_pow_sum e.support _ _

omit [CharP k p] in
theorem Leading.tail_single (hl : Leading p N I f i d) :
    (((f i).support.filter fun e => Index p i e = Index p i d).filter fun e =>
      p^2 * tailWt N e = p^2 * tailWt N d) = {d} := by
  ext e
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨he,hI⟩,ht⟩
    have hu : (⟨i,e⟩ : EndTerm) ∈ endFace p N I f i d :=
      endFace_mem.mpr ⟨⟨⟨hl.1.1,he⟩,hI⟩,Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos 2) ht⟩
    have eq := hl.endFace_unique hu rfl
    exact congrArg (fun u : EndTerm => u.2) eq
  · rintro rfl
    exact ⟨⟨hl.1.2,rfl⟩,rfl⟩

theorem Leading.small_tail [Infinite k] (hl : Leading p N I f i d) (hN : tailSize p I f N)
    (hm : ∀ R : WittVector p k,
      Small m (fun z => z * profileFun p (initial p (Index p i d) i (f i)) R z)) :
    Small m (fun z => z * (f i).coeff d * z^(p * tailWt p d)) := by
  let s := (f i).support.filter fun e => Index p i e = Index p i d
  let c (e : Exp) (z : k) := z * (f i).coeff e
  let v (z : k) (j : ℕ) := z^(p * tailPower p j)
  let w (j : ℕ) := p^2 * tailPower N j
  have hU (e : Exp) (he : e ∈ s) (j : ℕ) (hj : j ∈ e.support) (z : k) :
      TopAt (arcPoly p N z j) (w j) (v z j) :=
    arcPoly_top (hN i hl.1.1 e (Finset.mem_filter.mp he).1 j hj) z
  have hD (e : Exp) (he : e ∈ s) :
      (e.sum fun j l => w j * l) ≤ p^2 * tailWt N d := by
    obtain ⟨he,hI⟩ := Finset.mem_filter.mp he
    rw [show (e.sum fun j l => w j * l) = _ from arcPower_sum p N e]
    exact Nat.mul_le_mul_left _ (((hl.2 i e ⟨hl.1.1,he⟩).2 hI).1)
  have heval (r : k) : Small m (fun z =>
      ∑ e ∈ s, c e z * ∏ j ∈ e.support, (arcPoly p N z j).eval r ^ e j) := by
    simpa only [s, c, arcPoly_eval, profileFun, initial, selectTerms, map_sum,
      MvPolynomial.eval_monomial, Finsupp.prod, Finset.mul_sum, mul_assoc] using
      hm (WittVector.map (evalRingHom r) (drop (endAxis p N k)))
  have hs := small_leading_monomials s (fun e => e) c w (arcPoly p N) v hU hD heval
  simpa only [s, c, v, w, arcPower_sum, hl.tail_single, Finset.sum_singleton, arcLead_prod] using hs

theorem tail_extraction [Infinite k] :
    ∀ᶠ N : ℕ in atTop, ∀ i d, Leading p N I f i d → ∀ m : ℕ,
      (∀ R : WittVector p k,
        Small m (fun z => z * profileFun p (initial p (Index p i d) i (f i)) R z)) →
      p * tailWt p d + 1 ≤ m := by
  filter_upwards [tailSize_eventually p I f] with N hN
  intro i d hl m hm
  obtain ⟨P,hP,hval⟩ := hl.small_tail hN hm
  have he : P = C ((f i).coeff d) * X^(p * tailWt p d + 1) := by
    apply Polynomial.funext
    intro z
    rw [hval, eval_mul, eval_C, eval_pow, eval_X, pow_succ]
    ring
  have hc := MvPolynomial.mem_support_iff.mp hl.1.2
  rw [he, natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hc), natDegree_X_pow] at hP
  exact hP

end ABCHeight.WittArc
