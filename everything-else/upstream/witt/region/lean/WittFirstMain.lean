import WittFirstPair
import WittFirstBound

/-!
# Exact criterion for the first improvement on the opposite side

Fix a positive highest exponent b, residue r<p and extra degree q.
The ability to save one unit is equivalent to an explicit capacity test.
Whenever p^d divides q and d ≤ h, the same criterion is equivalent to
saving p^d units. A difference of two monomials attains the saving.
-/

noncomputable section
namespace ABCHeight.WittArc

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    {h b r q d D : ℕ}

def FirstPossible (k : Type*) [Field k] (p : ℕ) [Fact p.Prime]
    (h b r q D : ℕ) : Prop :=
  ∃ (Q R : MP k) (z : Exp),
    (∀ y ∈ Q.support, Fits (h+1) y) ∧
    (∀ y ∈ Q.support, wt p y ≤ r+p^h*b+q) ∧
    (∀ y ∈ R.support, wt p y+D ≤ r+(h+1)*(p^h*b)) ∧
    OnInverse p Q R ∧ z ∈ Q.support ∧ z h = b ∧ z 0%p = r

omit [CharP k p] in
lemma FirstPair.realizes (H : FirstPair k p h b r q D) (hr : r < p) :
    FirstPossible k p h b r q D := by
  obtain ⟨z,e,Q,R,_,_,hz,hb,h0,hfit,hn,hm,_,he⟩ := H
  exact ⟨Q,R,z,hfit,hn,hm,he,hz,hb,by rw [h0,Nat.mod_eq_of_lt hr]⟩

variable [Infinite k]

lemma FirstPossible.capacity (H : FirstPossible k p h b r q D)
    (hh : 0 < h) (hb : 0 < b) (hD : 0 < D) : p^h ≤ lowerCapacity p h q := by
  obtain ⟨Q,R,z,hfit,hn,hm,he,hz,hb',hr⟩ := H
  have hm' : ∀ y ∈ R.support, wt p y ≤ r+(h+1)*(p^h*b)-D :=
    fun y hy => by have := hm y hy; omega
  have hcut : r+(h+1)*(p^h*b)-D-z 0%p < (h+1)*(p^h*z h) := by
    rw [hb',hr]
    have hp := (Fact.out : p.Prime).pos
    have H₀ : 0 < (h+1)*(p^h*b) := by positivity
    omega
  have hc := first_capacity hh hfit hn hm' he hz hcut
  rwa [hr,hb',show r+p^h*b+q-r-p^h*b=q by omega] at hc

theorem first_iff (hh : 0 < h) (hb : 0 < b) (hr : r < p)
    (hd : d ≤ h) (hq : p^d ∣ q) :
    FirstPossible k p h b r q (p^d) ↔ p^h ≤ lowerCapacity p h q := by
  refine ⟨fun H => H.capacity hh hb (pow_pos (Fact.out : p.Prime).pos _),?_⟩
  exact fun hc => (first_pair hh hd hq hc hb r).realizes hr

theorem first_unit_iff (hh : 0 < h) (hb : 0 < b) (hr : r < p) :
    FirstPossible k p h b r q 1 ↔ p^h ≤ lowerCapacity p h q := by
  simpa only [pow_zero] using first_iff (k := k) (q := q) hh hb hr (Nat.zero_le h)
    (by rw [pow_zero]; exact one_dvd _)

end ABCHeight.WittArc
