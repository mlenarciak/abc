import IntegerMultiplier

/-!
For any positive primitive a+b=c with even b, the primitive
triples (a^t,c^t-a^t,c^t), t a power of two, turn one large
ratio b/rad(abc) into an explicit exponent bound for every m.
-/
namespace ABCHeight.Direct.Dyadic
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Real TwoNorms.Benchmark

private lemma split {a b c : ℕ} (h : a+b=c) (ha : 0 < a) (he : 2 ∣ b) (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ a^(2^n) + b*2^n*k = c^(2^n) := by
  induction n with
  | zero => exact ⟨1,by decide,by simpa using h⟩
  | succ n ih =>
    obtain ⟨k,hk,hc⟩ := ih
    obtain ⟨r,rfl⟩ := he
    refine ⟨k * (a^(2^n)+r*2^n*k),by positivity,?_⟩
    rw [pow_succ 2 n,pow_mul a,pow_mul c,← hc]
    ring

private lemma support {a b c k t n R : ℕ} (ht : 0 < t)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hk : 0 < k)
    (he : 2 ∣ b) (hR : supportSize (a,b,c) ≤ R) :
    supportSize (a^t,b*2^n*k,c^t) ≤ R*k := by
  let r := UniqueFactorizationMonoid.radical (M:=ℕ)
  have h₂ : 2 ∣ a*b*c :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right he a) c
  have hd : a^t*(b*2^n*k)*c^t ∣ (a*b*c)^(t+n)*k := by
    rw [pow_add, show a^t*(b*2^n*k)*c^t = (a^t*b*c^t)*2^n*k by ring]
    refine mul_dvd_mul_right (mul_dvd_mul ?_ (pow_dvd_pow_of_dvd h₂ n)) _
    rw [mul_pow,mul_pow]
    exact mul_dvd_mul_right (mul_dvd_mul_left _ (dvd_pow_self _ ht.ne')) _
  have aux (x y z : ℕ) : supportSize (x,y,z) = r (x*y*z) := by
    dsimp only [r]
    rw [Nat.radical_eq_prod_primeFactors]
    rfl
  rw [aux] at hR ⊢
  have hd' : r (a^t*(b*2^n*k)*c^t) ∣ r ((a*b*c)^(t+n)) * r k :=
    dvd_trans (UniqueFactorizationMonoid.radical_dvd_radical hd (by positivity))
      UniqueFactorizationMonoid.radical_mul_dvd
  dsimp only [r] at hd'
  rw [UniqueFactorizationMonoid.radical_pow _ (by omega : t+n ≠ 0)] at hd'
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) hd').trans
    (Nat.mul_le_mul hR (Nat.radical_le_self_iff.mpr hk.ne'))

/-- Raising the two odd terms to the same dyadic power multiplies
a certified lower bound on b/P by that power. -/
theorem amplify {a b c R : ℕ} (hac : Admissible (a,b,c))
    (he : 2 ∣ b) (hR : supportSize (a,b,c) ≤ R) (n : ℕ) :
    ∃ v, Admissible v ∧ v.2.2 = c^(2^n) ∧ b*2^n*supportSize v < R*v.2.2 := by
  have ha : 0 < a := hac.1
  have hb : 0 < b := hac.2.1
  have hc : 0 < c := height_pos hac
  have e : a+b=c := hac.2.2.1
  obtain ⟨k,hk,h⟩ := split e ha he n
  have cop : a.Coprime c := by rw [← e]; exact Nat.coprime_self_add_right.mpr hac.2.2.2
  have ht : 0 < 2^n := by positivity
  have hr : 0 < R := (support_pos _).trans_le hR
  refine ⟨(a^(2^n),b*2^n*k,c^(2^n)),⟨by dsimp; positivity,by dsimp; positivity,h,?_⟩,rfl,?_⟩
  · apply Nat.coprime_self_add_right.mp
    change (a^(2^n)).Coprime (a^(2^n) + b*2^n*k)
    rw [h]
    exact (cop.pow_left _).pow_right _
  · refine (Nat.mul_le_mul_left _ (support (n:=n) ht ha hb hc hk he hR)).trans_lt ?_
    change b*2^n*(R*k) < R*c^(2^n)
    rw [← h, show b*2^n*(R*k) = R*(b*2^n*k) by ring]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_left (by positivity)) hr

private lemma dyadic {x : ℝ} (h : 1 ≤ x) :
    ∃ n : ℕ, x ≤ 2^n ∧ (2:ℝ)^n < 2*x := by
  have E : ∃ k : ℕ, x ≤ 2^k := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt x (by norm_num : 1 < (2:ℝ))
    exact ⟨k,hk.le⟩
  refine ⟨Nat.find E,Nat.find_spec E,?_⟩
  cases t : Nat.find E with
  | zero => rw [pow_zero]; linarith
  | succ k =>
    have h' : ¬ x ≤ 2^k := Nat.find_min E (show k < Nat.find E by omega)
    rw [pow_succ]
    linarith

private lemma chord {x : ℝ} (h : 1 ≤ x) (h' : x ≤ 2) :
    x * log 2 ≤ log (2*x) := by
  have hc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (4 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show 0 ≤ 2-x by linarith) (show 0 ≤ x-1 by linarith)
    (show 2-x+(x-1)=1 by ring)
  have he : log 4 = 2 * log 2 := by
    simpa only [Nat.cast_ofNat,show (2:ℝ)^2=4 by norm_num] using log_pow (2:ℝ) 2
  simp only [smul_eq_mul,he] at hc
  rw [show (2-x)*2+(x-1)*4=2*x by ring] at hc
  linarith

private lemma estimate {M m t P C L : ℝ}
    (hM : 0 < M) (hm : 1 ≤ m) (hL : 0 < L)
    (ht : max m M / M ≤ t) (ht' : t ≤ 2*(max m M / M))
    (hP : 0 < P) (hb : 2*M*t*P < C) (hc : log C ≤ t*(L*log 2)) :
    (1+M/(L*max m M)) * log P < log C - log m := by
  have hm₀ : 0 < m := by linarith
  have hz : 0 < max m M := lt_max_of_lt_left hm₀
  let x := M*t/max m M
  have hx : 1 ≤ x := (one_le_div hz).mpr (by
    linarith [(div_le_iff₀ hM).mp ht])
  have hx' : x ≤ 2 := (div_le_iff₀ hz).mpr (by
    rw [← mul_div_assoc] at ht'
    linarith [(le_div_iff₀ hM).mp ht'])
  have hx₀ : 0 < x := by linarith
  have e : 2*x*m*P < C := by
    refine lt_of_le_of_lt ?_ hb
    calc
      _ ≤ 2*x*max m M*P := by gcongr; exact le_max_left _ _
      _ = 2*M*t*P := by dsimp [x]; field_simp
  have hpc : P < C := lt_of_le_of_lt (le_mul_of_one_le_left hP.le
    (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 2*x) hm)) e
  have hl := log_lt_log (by positivity) e
  rw [log_mul (by positivity) hP.ne', log_mul (by positivity) hm₀.ne'] at hl
  have he : M/(L*max m M) * (t*(L*log 2)) = x * log 2 := by
    dsimp [x]
    field_simp
  have hq : 0 < M/(L*max m M) := by positivity
  have haux := (mul_lt_mul_of_pos_left ((log_lt_log hP hpc).trans_le hc) hq).trans_le
    (he.le.trans (chord hx hx'))
  linarith

/-- A seed with 2 M R ≤ b and c ≤ 2^L gives a witness for every m. -/
theorem witness {a b c R : ℕ} (ht : Admissible (a,b,c)) (he : 2 ∣ b)
    (hR : supportSize (a,b,c) ≤ R) {L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hb : 2*M*R ≤ b) (hc : log c ≤ L*log 2)
    {m : ℕ} (hm : 0 < m) :
    ∃ v, Admissible v ∧ 1 + M/(L*max (m:ℝ) M) < adjusted m v := by
  obtain ⟨n,hn,hn'⟩ := dyadic ((one_le_div hM).mpr (le_max_right (m:ℝ) M))
  obtain ⟨v,hv,hc',h⟩ := amplify ht he hR n
  refine ⟨v,hv, (lt_div_iff₀ (slog_pos hv)).mpr ?_⟩
  apply estimate hM (by exact_mod_cast hm) hL hn hn'.le
    (by exact_mod_cast support_pos v)
  · have hr : (0:ℝ) < R := by exact_mod_cast (support_pos _).trans_le hR
    apply lt_of_mul_lt_mul_left _ hr.le
    calc
      _ = (2*M*R)*2^n*supportSize v := by ring
      _ ≤ b*(2:ℝ)^n*supportSize v := by gcongr
      _ < R*(v.2.2:ℝ) := by exact_mod_cast h
  · rw [hc',Nat.cast_pow,log_pow,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hc (by positivity)

/- The factors in Bonse's 2011 example are recorded in de Smit's table.
   The divisibility check needs no primality oracle. -/
private def A : ℕ := 2543^4*182587*2802983*85813163
private def B : ℕ := 2^15*3^77*11*173
private def C : ℕ := 5^56*245983
private def R : ℕ := 2543*182587*2802983*85813163*2*3*11*173*5*245983

private lemma bonse_support : supportSize (A,B,C) ≤ R := by
  have hd : A*B*C ∣ R^77 := by decide
  have hp : R ≠ 0 := by decide
  have hh := UniqueFactorizationMonoid.radical_dvd_radical hd (pow_ne_zero _ hp)
  rw [UniqueFactorizationMonoid.radical_pow R (by decide : 77 ≠ 0)] at hh
  have e : supportSize (A,B,C) = UniqueFactorizationMonoid.radical (A*B*C) := by
    rw [Nat.radical_eq_prod_primeFactors]
    rfl
  rw [e]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hp)
    (dvd_trans hh UniqueFactorizationMonoid.radical_dvd_self)

private lemma dyadic_fixed {a b c R : ℕ} (ht : Admissible (a,b,c)) (he : 2 ∣ b)
    (hR : supportSize (a,b,c) ≤ R) (hB : 2*108780000000*R ≤ b) (hC : c < 2^148)
    {m : ℕ} (hm : 0 < m) :
    ∃ v, Admissible v ∧ 1 + 735000000 / max (m:ℝ) 108780000000 < adjusted m v := by
  have hc : log c ≤ 148*log 2 := by
    have hc₀ : 0 < c := height_pos ht
    have u := log_le_log (by positivity : 0 < (c:ℝ))
      (show (c:ℝ) ≤ 2^148 by exact_mod_cast hC.le)
    rw [log_pow] at u
    exact_mod_cast u
  have H := witness (L:=148) (M:=108780000000) ht he
    hR (by norm_num) (by norm_num) (by exact_mod_cast hB) hc hm
  rw [div_mul_eq_div_div, show (108780000000:ℝ)/148=735000000 by norm_num] at H
  exact H

private lemma bonse_triple : Admissible (A,B,C) :=
  ⟨by decide,by decide,by decide,by decide⟩

/-- An explicit bound from Bonse's example. -/
theorem bonse {m : ℕ} (hm : 0 < m) :
    ∃ v, Admissible v ∧ 1 + 735000000 / max (m:ℝ) 108780000000 < adjusted m v :=
  dyadic_fixed bonse_triple (by decide) bonse_support (by decide) (by decide) hm

/-- Any integer inequality of this form gives a checkable starting point. -/
theorem power_test {t : RawTriple} (ht : Admissible t) {m k : ℕ}
    (hm : 0 < m) (hk : 0 < k)
    (h : m^k * supportSize t^(k+1) < t.2.2^k) :
    1+1/(k:ℝ) < adjusted m t := by
  have hp := support_pos t
  have H := log_lt_log (by positivity : 0 < (m:ℝ)^k * (supportSize t:ℝ)^(k+1))
    (show (m:ℝ)^k * (supportSize t:ℝ)^(k+1) < (t.2.2:ℝ)^k by exact_mod_cast h)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
    Nat.cast_add,Nat.cast_one] at H
  refine (lt_div_iff₀ (slog_pos ht)).mpr ?_
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  field_simp
  linarith

noncomputable def gap (m : ℕ) : ℝ :=
  if m = 1 then 1/3 else
  if m ≤ 1024 then 1/4 else
  735000000 / max (m:ℝ) 108780000000

theorem gap_pos (m : ℕ) : 0 < gap m := by
  unfold gap
  split_ifs <;> positivity

private lemma starting {t : RawTriple} {r : ℕ} (ht : Admissible t) (hR : supportSize t ≤ r)
    (h₃ : r^4 < t.2.2^3) (h₄ : 1024^4*r^5 < t.2.2^4)
    {m : ℕ} (hm : 0 < m) :
    ∃ v, Admissible v ∧ 1 + gap m < adjusted m v := by
  unfold gap
  split_ifs with h h
  · subst m
    have H := power_test ht (m:=1) (k:=3) (by decide) (by decide)
      (by rw [one_pow,one_mul]; exact (Nat.pow_le_pow_left hR 4).trans_lt h₃)
    exact ⟨_,ht,by simpa only [Nat.cast_ofNat] using H⟩
  · have H := power_test ht hm (k:=4) (by decide)
      ((Nat.mul_le_mul (Nat.pow_le_pow_left h 4) (Nat.pow_le_pow_left hR 5)).trans_lt h₄)
    exact ⟨_,ht,by simpa only [Nat.cast_ofNat] using H⟩
  · exact bonse hm

theorem start {m : ℕ} (hm : 0 < m) :
    ∃ v, Admissible v ∧ 1 + gap m < adjusted m v :=
  starting bonse_triple bonse_support (by decide) (by decide) hm

/-- The best attainable exponent has an explicit gap above one. -/
theorem lower {m : ℕ} (hm : 0 < m) {t : RawTriple} (ht : adjustedBest m t) :
    1 + gap m < adjusted m t := by
  obtain ⟨v,hv,h⟩ := start hm
  exact h.trans_le (ht.2 _ hv)

/-- A finite list specified solely in terms of m. -/
theorem finite {m : ℕ} (hm : 0 < m) {t : RawTriple} :
    adjustedBest m t ↔ t ∈ candidates (3^tower (smallest (gap m))) ∧
      ∀ u ∈ candidates (3^tower (smallest (gap m))), adjusted m u ≤ adjusted m t := by
  obtain ⟨v,hv,h⟩ := start hm
  exact adjusted_finite hm (gap_pos m) hv ((score_test_adjusted hm hv _).mpr h)

/-- Increasing the integer multiplier strictly decreases the optimal exponent. -/
theorem strict {m n : ℕ} (hm : 0 < m) (hmn : m < n)
    {t u : RawTriple} (ht : adjustedBest m t) (hu : adjustedBest n u) :
    adjusted n u < adjusted m t :=
  lt_of_lt_of_le (div_lt_div_of_pos_right (sub_lt_sub_left
    (log_lt_log (by positivity : 0 < (m:ℝ)) (by exact_mod_cast hmn)) _) (slog_pos hu.1))
    (ht.2 _ hu.1)

#print axioms amplify
#print axioms witness
#print axioms bonse
#print axioms power_test
#print axioms start
#print axioms lower
#print axioms finite
#print axioms strict

end ABCHeight.Direct.Dyadic
