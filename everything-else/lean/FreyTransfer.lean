import Mathlib

namespace ABCFanout.FreyTransfer
open UniqueFactorizationMonoid

def K (x y : ℕ) := x^2+x*y+y^2
def N (x y : ℕ) := x*y*(x+y)
def E (x y : ℕ) := N x y/2
def D (x y : ℕ) := (y-x)*(2*x+y)*(x+2*y)/2

theorem doubled {x y : ℕ} (h : x ≤ y) :
    2*E x y=N x y ∧ 2*D x y=(y-x)*(2*x+y)*(x+2*y) := by
  have n : 2 ∣ N x y := by
    unfold N
    by_cases hx : 2 ∣ x
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx _) _
    by_cases hy : 2 ∣ y
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hy _) _
    exact dvd_mul_of_dvd_right (by omega : 2 ∣ x+y) _
  have d : 2 ∣ (y-x)*(2*x+y)*(x+2*y) := by
    by_cases hx : 2 ∣ x
    · exact dvd_mul_of_dvd_right (by omega : 2 ∣ x+2*y) _
    by_cases hy : 2 ∣ y
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega : 2 ∣ 2*x+y) _) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by omega : 2 ∣ y-x) _) _
  exact ⟨Nat.mul_div_cancel' n,Nat.mul_div_cancel' d⟩

theorem identity {x y : ℕ} (h : x ≤ y) : D x y^2+27*E x y^2=K x y^3 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨e,d⟩ := doubled (Nat.le_add_right x k)
  rw [Nat.add_sub_cancel_left] at d
  unfold N at e
  unfold K
  nlinarith only [congrArg (fun t : ℕ => t^2) e,congrArg (fun t : ℕ => t^2) d]

theorem coprime_K {x y : ℕ} (cp : x.Coprime y) : (K x y).Coprime (N x y) := by
  have a : (K x y).Coprime x := by
    rw [show K x y=y^2+(x+y)*x by unfold K; ring]
    simpa using cp.symm.pow_left 2
  have b : (K x y).Coprime y := by
    rw [show K x y=x^2+(x+y)*y by unfold K; ring]
    simpa using cp.pow_left 2
  have xy : (x*y).Coprime (x+y) := (by simpa using cp : x.Coprime (x+y)).mul_left
    (by simpa using cp.symm : y.Coprime (x+y))
  have c : (K x y).Coprime (x+y) := by
    by_contra neg
    obtain ⟨p,hp,pK,pz⟩ := Nat.Prime.not_coprime_iff_dvd.mp neg
    have q : p ∣ K x y+x*y := by
      rw [show K x y+x*y=(x+y)^2 by unfold K; ring]
      exact dvd_pow pz (by decide)
    have pq : p ∣ x*y := (Nat.dvd_add_right pK).mp q
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,pq,pz⟩) xy
  exact (a.mul_right b).mul_right c

theorem primitive {x y : ℕ} (h : x ≤ y) (cp : x.Coprime y) (three : 3 ∣ N x y) :
    (D x y^2).Coprime (27*E x y^2) := by
  have en : E x y ∣ N x y := ⟨2,by rw [mul_comm]; exact (doubled h).1.symm⟩
  have ck := coprime_K cp
  have c3 := (ck.coprime_dvd_right three).pow_right 3
  have ce := (ck.coprime_dvd_right en).pow_right 2
  have out : (27*E x y^2).Coprime (K x y^3) := ((c3.mul_right ce).symm).pow_right 3
  rw [←identity h] at out
  simpa using out.symm

theorem radical_bound {x y : ℕ} (hx : 0 < x) (h : x < y) (three : 3 ∣ N x y) :
    radical (K x y^3*D x y^2*(27*E x y^2)) ≤ K x y*D x y*radical (N x y) := by
  have hy : 0 < y := hx.trans h
  have np : 0 < N x y := by unfold N; positivity
  have kp : 0 < K x y := by unfold K; positivity
  have dp : 0 < D x y := by
    have eq := (doubled h.le).2
    have pos := Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt h) (by omega : 0 < 2*x+y)) (by omega : 0 < x+2*y)
    omega
  have en : E x y ∣ N x y := ⟨2,by rw [mul_comm]; exact (doubled h.le).1.symm⟩
  have div : 27*E x y^2 ∣ N x y^5 := by
    exact (show 3^3*E x y^2 ∣ N x y^3*N x y^2 from mul_dvd_mul (pow_dvd_pow_of_dvd three _) (pow_dvd_pow_of_dvd en _)) |>.trans (by rw [←pow_add])
  have r := radical_dvd_radical div (pow_ne_zero _ np.ne')
  rw [radical_pow _ (by decide)] at r
  have tot := radical_mul_dvd (a:=K x y^3*D x y^2) (b:=27*E x y^2) |>.trans
    (mul_dvd_mul (radical_mul_dvd (a:=K x y^3) (b:=D x y^2)) r)
  rw [radical_pow _ (by decide),radical_pow _ (by decide)] at tot
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos kp dp) (Nat.radical_pos _))
    (tot.trans (mul_dvd_mul_right (mul_dvd_mul radical_dvd_self radical_dvd_self) _))

theorem arch {x y : ℕ} (h : x ≤ y) : 2*(x+y)*D x y ≤ 3*K x y^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have d := (doubled (Nat.le_add_right x k)).2
  rw [Nat.add_sub_cancel_left] at d
  calc
    _ = (x+(x+k))*(2*D x (x+k)) := by ring
    _ ≤ _ := by rw [d]; unfold K; ring_nf; omega

theorem transfer {x y : ℕ} (hx : 0 < x) (h : x < y) (three : 3 ∣ N x y) :
    2*(x+y)*radical (K x y^3*D x y^2*(27*E x y^2)) ≤ 3*K x y^3*radical (N x y) := by
  calc
    _ ≤ 2*(x+y)*(K x y*D x y*radical (N x y)) := Nat.mul_le_mul_left _ (radical_bound hx h three)
    _ = (2*(x+y)*D x y)*(K x y*radical (N x y)) := by ring
    _ ≤ (3*K x y^2)*(K x y*radical (N x y)) := Nat.mul_le_mul_right _ (arch h.le)
    _ = _ := by ring

#print axioms identity
#print axioms primitive
#print axioms transfer
end ABCFanout.FreyTransfer
