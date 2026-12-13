import FreyTransfer

namespace ABCFanout.SplitSextic
open UniqueFactorizationMonoid

def form (v t : ℕ) := v*t*(v+t)*(2*v+t)*(3*v+t)*(3*v+2*t)
def source (v t : ℕ) := v*(v+t)*(2*v+t)
def partner (v t : ℕ) := t*(3*v+t)*(3*v+2*t)

def interior (v t : ℕ) := (v+t)*(2*v+t)*(3*v+t)*(3*v+2*t)

theorem boundary_gcd {v t : ℕ} (cp : v.Coprime t) :
    (v*t).gcd (interior v t) = v.gcd 2 * t.gcd 18 := by
  have iv : interior v t = 2*t^4+v*(15*t^3+40*t^2*v+45*t*v^2+18*v^3) := by
    unfold interior; ring
  have it : interior v t = 18*v^4+t*(45*v^3+40*v^2*t+15*v*t^2+2*t^3) := by
    unfold interior; ring
  rw [cp.mul_gcd]
  congr 1
  · rw [iv,Nat.gcd_add_mul_left_right,(cp.symm.pow_left 4).gcd_mul_right_cancel_right]
  · rw [it,Nat.gcd_add_mul_left_right,(cp.pow_left 4).gcd_mul_right_cancel_right]

#print axioms boundary_gcd

theorem swap (v t : ℕ) : form t (3*v)=27*form v t := by unfold form; ring
theorem normalize (v k : ℕ) : form v (3*k)=27*form k v := by unfold form; ring
theorem split (v t : ℕ) : form v t = source v t * partner v t := by
  unfold form source partner; ring

theorem boundary (v t : ℕ) :
    9*v*t*(2*v+t)^4 ≤ 8*form v t ∧ form v t ≤ 2*v*t*(2*v+t)^4 := by
  constructor <;> unfold form <;> ring_nf <;> omega

theorem direct {v t : ℕ} (ht : 0<t) :
    radical (form v t) ≤ 2*(2*v+t)^3*radical (source v t) := by
  have hp : 0 < partner v t := by unfold partner; positivity
  have hr : radical (form v t) ≤ radical (source v t)*partner v t := by
    rw [split]
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) hp)
      (radical_mul_dvd.trans (mul_dvd_mul (dvd_refl _) radical_dvd_self))
  have h : partner v t ≤ 2*(2*v+t)^3 := by unfold partner; ring_nf; omega
  calc
    _ ≤ _ := hr
    _ ≤ radical (source v t)*(2*(2*v+t)^3) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

open FreyTransfer

theorem coordinates (v t : ℕ) :
    2*E v (v+t) = source v t ∧ 2*D v (v+t) = partner v t := by
  obtain ⟨e,d⟩ := doubled (Nat.le_add_right v t)
  constructor
  · convert e using 1; unfold N source; ring
  · rw [Nat.add_sub_cancel_left] at d
    convert d using 1; unfold partner; ring

theorem exact_gcd {v t : ℕ} (cp : v.Coprime t) :
    (source v t).gcd (partner v t)=2 := by
  obtain ⟨e,d⟩ := coordinates v t
  have cc : v.Coprime (v+t) := by simpa using cp
  have ck := coprime_K cc
  have en : E v (v+t) ∣ N v (v+t) :=
    ⟨2,by rw [mul_comm]; exact (doubled (Nat.le_add_right v t)).1.symm⟩
  have ce := ck.coprime_dvd_right en
  have ed : (E v (v+t)).Coprime (D v (v+t)) := by
    by_contra neg
    obtain ⟨p,hp,pe,pd⟩ := Nat.Prime.not_coprime_iff_dvd.mp neg
    have pk : p ∣ K v (v+t)^3 := by
      rw [←identity (Nat.le_add_right v t)]
      exact dvd_add (dvd_pow pd (by decide)) (dvd_mul_of_dvd_right (dvd_pow pe (by decide)) _)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hp.dvd_of_dvd_pow pk,pe⟩) ce
  rw [←e,←d,Nat.gcd_mul_left,ed.gcd_eq_one,mul_one]

theorem sharper_direct {v t : ℕ} (ht : 0<t) :
    4*radical (form v t) ≤ 9*t*(2*v+t)^2*radical (source v t) := by
  have hp : 0 < partner v t := by unfold partner; positivity
  have hr : radical (form v t) ≤ radical (source v t)*partner v t := by
    rw [split]
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) hp)
      (radical_mul_dvd.trans (mul_dvd_mul (dvd_refl _) radical_dvd_self))
  have h : 4*partner v t ≤ 9*t*(2*v+t)^2 := by unfold partner; ring_nf; omega
  calc
    _ ≤ 4*(radical (source v t)*partner v t) := Nat.mul_le_mul_left 4 hr
    _ = (4*partner v t)*radical (source v t) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

theorem frey_support {v t : ℕ} (hv : 0<v) (ht : 0<t) (h3 : 3 ∣ source v t) :
    radical (K v (v+t)^3 * D v (v+t)^2 * (27*E v (v+t)^2)) ≤
      K v (v+t) * radical (form v t) := by
  let k := K v (v+t)
  let d := D v (v+t)
  let e := E v (v+t)
  let w := k*form v t
  have wk : k ∣ w := dvd_mul_right k _
  have wf : form v t ∣ w := dvd_mul_left _ _
  have se : source v t ∣ form v t := by rw [split]; exact dvd_mul_right _ _
  have sd : partner v t ∣ form v t := by rw [split]; exact dvd_mul_left _ _
  obtain ⟨ec,dc⟩ := coordinates v t
  have we : e ∣ w := (show e ∣ source v t from ⟨2, by rw [mul_comm]; exact ec.symm⟩).trans (se.trans wf)
  have wd : d ∣ w := (show d ∣ partner v t from ⟨2, by rw [mul_comm]; exact dc.symm⟩).trans (sd.trans wf)
  have w3 := h3.trans (se.trans wf)
  have total : k^3*d^2*(27*e^2) ∣ w^10 := by
    convert mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd wk 3) (pow_dvd_pow_of_dvd wd 2))
      (mul_dvd_mul (pow_dvd_pow_of_dvd w3 3) (pow_dvd_pow_of_dvd we 2)) using 1 <;> first | rfl | ring
  have wp : 0<w := by dsimp [w,k,K,form]; positivity
  have r := radical_dvd_radical total (pow_ne_zero _ wp.ne')
  rw [radical_pow _ (by decide)] at r
  have kp : 0<k := by dsimp [k,K]; positivity
  exact Nat.le_of_dvd (Nat.mul_pos kp (Nat.radical_pos _)) <|
    r.trans (radical_mul_dvd.trans (mul_dvd_mul radical_dvd_self (dvd_refl _)))

#print axioms exact_gcd
#print axioms sharper_direct
#print axioms frey_support
#print axioms swap
#print axioms normalize
#print axioms boundary
#print axioms direct
end ABCFanout.SplitSextic
