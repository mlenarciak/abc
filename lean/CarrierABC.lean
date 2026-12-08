import BalancedPower
import CyclotomicOrder
import FreyTransfer

namespace ABCFanout.CarrierABC
open UniqueFactorizationMonoid Iut FreyTransfer

/-- All restrictions refer to the displayed positive integer solution. -/
def RestrictedAt (k : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, ∀ X Y Z : ℕ, 0 < X → 0 < Y →
    (X^2).Coprime (3*Y^2) → X^2+3*Y^2=Z^3 → 35 ∣ Y →
    (∀ p : ℕ, p.Prime → p ∣ Z → 72 ∣ p-1) →
    k*(3*Y^2) ≤ Z^3 → ((Z^3:ℕ):ℝ) ≤ A*((radical (X^2*(3*Y^2)*Z^3):ℕ):ℝ)^(1+δ)

abbrev Restricted := RestrictedAt 0

private theorem local_dvd {p u c : ℕ} (hp : p.Prime) (hd : p-1 ∣ 12) (lt : u < c) :
    p ∣ N (u^12) (c^12-u^12) := by
  letI : Fact p.Prime := ⟨hp⟩
  have le := Nat.pow_le_pow_left lt.le 12
  rw [←ZMod.natCast_eq_zero_iff]
  unfold N
  push_cast [Nat.cast_sub le]
  by_cases a : (u:ZMod p)=0
  · simp [a]
  by_cases b : (c:ZMod p)=0
  · simp [b]
  obtain ⟨k,hk⟩ := hd
  have up : (u:ZMod p)^12=1 := by rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one a,one_pow]
  have cp : (c:ZMod p)^12=1 := by rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one b,one_pow]
  simp [up,cp]

/-- For the degree-twelve image the smaller Frey summand is at most 2^-20 of the cube. -/
theorem thin {x y : ℕ} (size : 4096*x ≤ x+y) :
    1048576*(27*E x y^2) ≤ K x y^3 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 4095*x ≤ y by omega)
  have e := (doubled (show x ≤ 4095*x+k by omega)).1
  unfold N at e
  have sq := congrArg (fun t : ℕ => t^2) e
  change (2*E x (4095*x+k))^2 = _ at sq
  apply (Nat.mul_le_mul_left_iff (by decide : 0 < 4)).mp
  calc
    _ = (1048576*27)*(2*E x (4095*x+k))^2 := by ring
    _ ≤ _ := by rw [sq]; unfold K; ring_nf; omega

/-- Every primitive input has an actual carrier witness, a height ceiling and
a cross-multiplied defect comparison. -/
theorem carrier {u c : ℕ} (hu : 0 < u) (half : 2*u ≤ c) (cop : u.Coprime c) :
    ∃ X Y Z : ℕ, 0 < X ∧ 0 < Y ∧ (X^2).Coprime (3*Y^2) ∧ X^2+3*Y^2=Z^3 ∧
      35 ∣ Y ∧ (∀ p : ℕ, p.Prime → p ∣ Z → 72 ∣ p-1) ∧
      1048576*(3*Y^2) ≤ Z^3 ∧ Z^3 ≤ c^72 ∧ c*radical (X^2*(3*Y^2)*Z^3) ≤ 3*Z^3*radical (u*(c-u)*c) := by
  let x := u^12
  let y := c^12-x
  have lt : u < c := by omega
  have xp : 0 < x := pow_pos hu _
  have small : 2^12*x ≤ c^12 := PowerPairs.cusp half 12
  have hxy : x < y := by dsimp [y]; norm_num at small; omega
  have sum : x+y=c^12 := by dsimp [y]; omega
  have cp := (PowerPairs.powered_primitive lt hu cop (by decide : 0 < 12)).2.2.1
  have th : 3 ∣ N x y := local_dvd (by decide) (by decide) lt
  have f : 5 ∣ N x y := local_dvd (by decide) (by decide) lt
  have t : 7 ∣ N x y := local_dvd (by decide) (by decide) lt
  have div35 : 35 ∣ N x y := (show Nat.Coprime 5 7 by decide).mul_dvd_of_dvd_of_dvd f t
  have ee := (doubled hxy.le).1
  rw [←ee] at div35
  have dy : 35 ∣ 3*E x y := dvd_mul_of_dvd_right
    ((show Nat.Coprime 35 2 by decide).dvd_of_dvd_mul_left div35) _
  have form : 3*(3*E x y)^2=27*E x y^2 := by ring
  have dp : 0 < D x y := by
    have d := (doubled hxy.le).2
    have := Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt hxy) (by omega : 0 < 2*x+y)) (by omega : 0 < x+2*y)
    omega
  have ep : 0 < 3*E x y := by
    have n : 0 < N x y := by have yp := xp.trans hxy; unfold N; positivity
    omega
  refine ⟨D x y,3*E x y,K x y,dp,ep,by rw [form]; exact primitive hxy.le cp th,
    by rw [form]; exact identity hxy.le,dy,?_,by rw [form]; exact thin (by rw [sum]; exact small),?_,?_⟩
  · intro p hp pk
    letI : Fact p.Prime := ⟨hp⟩
    have notN : ¬p ∣ N x y := by
      intro h
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,pk,h⟩) (coprime_K cp)
    have h2 : 2 ∣ N x y := ⟨_,ee.symm⟩
    have five : 5 ≤ p := by
      by_contra! h
      have lo := hp.two_le
      interval_cases p <;> contradiction
    have nc : ¬p ∣ c := by
      intro h
      apply notN
      unfold N
      rw [sum]
      exact dvd_mul_of_dvd_right (dvd_pow h (by decide)) _
    have nu : ¬p ∣ u := fun h => notN
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow h (by decide : 12≠0)) _) _)
    have polynomial : K x y+x*c^12=(c^12)^2+x^2 := by
      rw [←sum]; unfold K; ring
    have eq := congrArg (fun n : ℕ => (n:ZMod p)) polynomial
    push_cast at eq
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr pk,zero_add] at eq
    have poly : ((c:ZMod p)^12)^2-(c:ZMod p)^12*(u:ZMod p)^12+((u:ZMod p)^12)^2=0 := by
      simp only [x,Nat.cast_pow] at eq
      linear_combination -eq
    exact CyclotomicOrder.prime_congruence five (mt (ZMod.natCast_eq_zero_iff _ _).mp nc)
      (mt (ZMod.natCast_eq_zero_iff _ _).mp nu) 1 2 1 poly
  · have k : K x y ≤ (c^12)^2 := by rw [←sum]; unfold K; nlinarith
    exact (Nat.pow_le_pow_left k 3).trans_eq (by ring)
  · rw [form,show D x y^2*(27*E x y^2)*K x y^3=K x y^3*D x y^2*(27*E x y^2) by ring]
    have T := transfer xp hxy th
    rw [sum] at T
    have bound := PowerPairs.radical_half (m:=12) hu half (by decide)
    have bN : radical (N x y) ≤ 2*c^11*radical (u*(c-u)*c) := by
      unfold N; rw [sum]; exact bound
    have b := T.trans (Nat.mul_le_mul_left _ bN)
    have hc : 0 < c^11 := pow_pos (by omega) _
    apply (Nat.mul_le_mul_left_iff (Nat.mul_pos (by decide : 0<2) hc)).mp
    calc
      _ = 2*c^12*radical (K x y^3*D x y^2*(27*E x y^2)) := by ring
      _ ≤ _ := b
      _ = _ := by ring

theorem classical_of_restricted {k : ℕ} (hk : k ≤ 1048576) (ass : RestrictedAt k) : ClassicalABC := by
  intro ε he
  let δ := ε/(72*(1+ε))
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨A,H⟩ := ass δ hd
  let B := max A 1
  have Bp : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C := (3*B)^(1+ε)
  refine ⟨C,?_⟩
  intro a b c ha hb cp hs
  suffices ordered : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → a+b=c → a ≤ b →
      (c:ℝ) ≤ C*((radical (a*b*c):ℕ):ℝ)^(1+ε) by
    rcases le_total a b with h|h
    · exact ordered a b ha hb cp hs h
    · simpa only [Nat.mul_comm b a] using ordered b a hb ha cp.symm (by omega) h
  intro a b ha hb cp hs hab
  obtain ⟨X,Y,Z,hX,hY,prim,eq,dy,pr,thin_bound,height,price⟩ := carrier ha (by omega : 2*a≤c)
    (by simpa [←hs] using cp)
  rw [show c-a=b by omega] at price
  let R : ℝ := ((radical (a*b*c):ℕ):ℝ)
  let S : ℝ := ((radical (X^2*(3*Y^2)*Z^3):ℕ):ℝ)
  let T : ℝ := ((Z^3:ℕ):ℝ)
  have hc : (0:ℝ) < c := by exact_mod_cast (show 0<c by omega)
  have hp : 0 < T := by dsimp [T]; exact_mod_cast (show 0<Z^3 by rw [←eq]; positivity)
  have rp : 0 < R := by dsimp [R]; exact_mod_cast Nat.radical_pos _
  have sp : 0 < S := by dsimp [S]; exact_mod_cast Nat.radical_pos _
  have hprice : (c:ℝ)*S ≤ 3*T*R := by dsimp [S,T,R]; exact_mod_cast price
  have cap : T ≤ (c:ℝ)^72 := by dsimp [T]; exact_mod_cast height
  have hH : T ≤ B*S^(1+δ) := (H _ _ _ hX hY prim eq dy pr ((Nat.mul_le_mul_right _ hk).trans thin_bound)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg sp.le _))
  have logs := Real.log_le_log (mul_pos hc sp) hprice
  rw [Real.log_mul hc.ne' sp.ne',Real.log_mul (by positivity) rp.ne',Real.log_mul (by norm_num) hp.ne'] at logs
  have Hl := Real.log_le_log hp hH
  rw [Real.log_mul Bp.ne' (Real.rpow_pos_of_pos sp _).ne',Real.log_rpow sp] at Hl
  have capl := Real.log_le_log hp cap
  rw [Real.log_pow] at capl
  have c1 : (1:ℝ) ≤ c := by exact_mod_cast (show 1≤c by omega)
  have cpos := Real.log_nonneg c1
  have bp := Real.log_nonneg (show 1 ≤ B from le_max_right _ _)
  have l : Real.log c ≤ Real.log 3+Real.log B+Real.log R+δ*(72*Real.log c) := by
    by_cases sm : S ≤ T
    · have h := (Real.log_le_log sp sm).trans capl
      push_cast at h
      nlinarith [mul_le_mul_of_nonneg_left h hd.le]
    · have h := Real.log_le_log hp (le_of_not_ge sm)
      nlinarith [mul_nonneg hd.le cpos]
  have e : (1+ε)*(δ*72)=ε := by dsimp [δ]; field_simp
  have scaled := mul_le_mul_of_nonneg_left l (show 0 ≤ 1+ε by linarith)
  have tidy : (1+ε)*(δ*(72*Real.log c))=ε*Real.log c := by calc
    _ = ((1+ε)*(δ*72))*Real.log c := by ring
    _ = _ := by rw [e]
  rw [mul_add,tidy] at scaled
  change (c:ℝ) ≤ C*R^(1+ε)
  rw [←Real.log_le_log_iff hc (mul_pos (Real.rpow_pos_of_pos (by positivity : 0 < 3*B) _) (Real.rpow_pos_of_pos rp _))]
  rw [Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' (Real.rpow_pos_of_pos rp _).ne',
    Real.log_rpow (by positivity),Real.log_mul (by norm_num) Bp.ne',Real.log_rpow rp]
  linarith only [scaled]

theorem restrictedAt_iff_integer {k : ℕ} (hk : k ≤ 1048576) : RestrictedAt k ↔ ClassicalABCInt := by
  refine ⟨fun h => classicalABCInt_of_nat (classical_of_restricted hk h),?_⟩
  intro hi δ hd
  obtain ⟨A,hA⟩ := classicalABC_of_int hi δ hd
  exact ⟨A,fun X Y Z hX hY cp eq _ _ _ => hA _ _ _ (pow_pos hX _) (by positivity) cp eq⟩

theorem restricted_iff_integer : Restricted ↔ ClassicalABCInt := restrictedAt_iff_integer (by decide)

#print axioms restrictedAt_iff_integer
#print axioms carrier
#print axioms restricted_iff_integer
end ABCFanout.CarrierABC

