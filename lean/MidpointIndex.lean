import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
For m p² = 1 + 169·841^n and p at least 29^(3n/4), prove an explicit
lower bound on t = (a p - b)/D, where D also divides c Q - d.
Here Q = 13^i·29^j with i ≤ 2 and j ≤ n. The proof uses the integral
ratios of Q², Q³ and 169·841^n after clearing powers of 13.
-/
namespace MidpointIndex

private theorem residue (m p a b : ℤ) (n : ℕ)
    (hf : m*p^2 = 1+169*841^n)
    (hred : ¬ (2 ∣ a ∧ 2 ∣ b)) : m*b^2 ≠ a^2 := by
  intro he
  have E := congrArg (fun x : ℤ => (x : ZMod 4)) hf
  have H := congrArg (fun x : ℤ => (x : ZMod 4)) he
  push_cast at E H
  rw [show (841:ZMod 4) = 1 by decide,one_pow,mul_one] at E
  have C : ∀ M P A B : ZMod 4, M*P^2=1+169 → M*B^2=A^2 → 2*A=0 ∧ 2*B=0 :=
    by decide
  obtain ⟨u,v⟩ := C m p a b E H
  have aux : ∀ z : ℤ, 2 * (z : ZMod 4) = 0 → 2 ∣ z := by
    intro z hz
    have hh : ((2*z:ℤ) : ZMod 4) = 0 := by push_cast; exact hz
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
    norm_num at hh
    omega
  exact hred ⟨aux a u,aux b v⟩

private theorem coefficient {m a b A : ℤ}
    (hm : 0 < m) (ha : 0 < a) (haA : a ≤ A) (hb : b ≠ 0) (hbA : |b| ≤ A)
    (hc : m*b^2 ≠ a^2) :
    m ≤ 2*A^2*|m*b^2-a^2| ∧ |m*b^2-a^2| ≤ 2*m*A^2 := by
  have h1 : 1 ≤ |m*b^2-a^2| := by
    have := abs_pos.mpr (sub_ne_zero.mpr hc)
    omega
  have ha2 := pow_le_pow_left₀ ha.le haA 2
  have hA : 1 ≤ A^2 := one_le_pow₀ (by omega)
  have h2 := pow_le_pow_left₀ (abs_nonneg b) hbA 2
  rw [sq_abs] at h2
  have hb2 : 1 ≤ b^2 := by have := sq_pos_of_ne_zero hb; omega
  have h3 := mul_le_mul_of_nonneg_left h2 hm.le
  have h4 := le_mul_of_one_le_left (sq_nonneg A) (show 1 ≤ m by omega)
  constructor
  · have u := le_mul_of_one_le_left (abs_nonneg (m*b^2-a^2)) hA
    have v := le_mul_of_one_le_right (sq_nonneg A) h1
    have w := le_mul_of_one_le_right hm.le hb2
    linarith only [u,v,w,ha2,le_abs_self (m*b^2-a^2)]
  · apply abs_le.mpr
    constructor <;> linarith only [ha2,h3,h4,sq_nonneg a,show 0 ≤ m*b^2 by positivity]

private theorem compare {X Y D : ℤ} (hD : 2*|X| < D)
    (hd : D ∣ X-Y) : |X| ≤ |Y| := by
  by_contra! h
  have hne : X-Y ≠ 0 := sub_ne_zero.mpr (by intro hxy; rw [hxy] at h; omega)
  have u := Int.le_of_dvd (abs_pos.mpr hne) (show D ∣ |X-Y| by rw [← Int.natCast_natAbs, Int.dvd_natAbs]; exact hd)
  have v := abs_sub X Y
  omega

private theorem congruence {m a b c d D Q U p E R : ℤ} {k : ℕ}
    (hf : m*p^2 = 1+U^2) (hr : R*Q^k = E*U^2)
    (hP : D ∣ a*p-b) (hQ : D ∣ c*Q-d) :
    D ∣ E*c^k*(m*b^2-a^2)-a^2*d^k*R := by
  have du : D ∣ (a*p)^2-b^2 := by
    rw [sq_sub_sq]
    exact dvd_mul_of_dvd_right hP _
  have dv : D ∣ (c*Q)^k-d^k := hQ.trans (sub_dvd_pow_sub_pow _ _ _)
  have he : E*c^k*(m*b^2-a^2)-a^2*d^k*R =
      a^2*R*((c*Q)^k-d^k)-E*c^k*m*((a*p)^2-b^2) := by
    rw [mul_pow c Q k]
    linear_combination E*c^k*a^2 * hf - a^2*c^k * hr
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right dv _) (dvd_mul_of_dvd_right du _)

private theorem small_power {m a b c d D Q U p A E R : ℤ} {k : ℕ}
    (hk : k ≤ 3) (hm : 0 < m) (ha : 0 < a) (hc : 0 < c)
    (hE : 0 < E) (he : E ≤ 28561) (hR : 0 < R) (hq : 0 < Q)
    (haA : a ≤ A) (hcA : c ≤ A) (hdA : |d| ≤ A)
    (h₁ : m ≤ 2*A^2*|m*b^2-a^2|) (h₂ : |m*b^2-a^2| ≤ 2*m*A^2)
    (hD : 200000*m*A^5 < D)
    (hf : m*p^2 = 1+U^2) (hr : R*Q^k = E*U^2)
    (hP : D ∣ a*p-b) (hQ : D ∣ c*Q-d) :
    (c*Q)^k ≤ 2*A^(4+k)*p^2 := by
  have hA : 0 < A := ha.trans_le haA
  have ca := (pow_le_pow_left₀ hc.le hcA k).trans (pow_le_pow_right₀ (by omega : 1 ≤ A) hk)
  have hx : 2*|E*c^k*(m*b^2-a^2)| < D := by
    rw [abs_mul,abs_of_pos (show 0 < E*c^k by positivity)]
    have u := mul_le_mul he ca (by positivity) (by decide)
    have v := mul_le_mul u h₂ (abs_nonneg _) (by positivity)
    linarith only [v,hD,show 0 < m*A^5 by positivity]
  have z := compare hx (congruence hf hr hP hQ)
  rw [abs_mul,abs_of_pos (show 0 < E*c^k by positivity),abs_mul,abs_mul,abs_pow,
      abs_of_pos hR,sq_abs,abs_pow] at z
  have w := mul_le_mul (pow_le_pow_left₀ ha.le haA 2)
    (pow_le_pow_left₀ (abs_nonneg d) hdA k) (by positivity) (by positivity)
  have w' := z.trans (mul_le_mul_of_nonneg_right w hR.le)
  have w₁ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ E*c^k*Q^k by positivity)
  have w₂ := mul_le_mul_of_nonneg_left w' (show 0 ≤ 2*A^2*Q^k by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < E*m by positivity)
  rw [mul_pow c Q k, pow_add A 4 k]
  have h₃ : R*Q^k ≤ E*m*p^2 := by
    rw [hr,mul_assoc E m,hf]
    linarith only [hE]
  have w₃ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2*A^4*A^k by positivity)
  linarith only [w₁,w₂,w₃]

/-- The extra integer obtained by dividing the cubic term by U². -/
theorem midpoint_identity {m p U Q T J h B : ℤ}
    (hf : m*p^2 = 1+U^2) (hb : B*U^2 = 169*Q^3)
    (hj : h*p = T*Q+J) :
    (m*T^3*B-169*h^2*T*Q+338*h^2*J)*p^2 =
      T^3*B + 169*(3*h*p-J)*J^2 := by
  linear_combination T^3*B*hf + T^3*hb -
    169*((T*Q-2*J)*(h*p+T*Q+J)+3*J^2)*hj

private theorem index_from_cube {m p U Q T J h B A t : ℤ}
    (hp : 0 < p) (hT : 0 < T) (hq : 0 < Q) (hh : 0 < h) (hb : 0 < B)
    (ha : 1 ≤ A) (ht : 0 < t)
    (hf : m*p^2 = 1+U^2) (he : B*U^2 = 169*Q^3)
    (hj : h*p = T*Q+J) (h₁ : B ≤ 28561*Q) (h₂ : T*Q ≤ 2*h*p)
    (h₃ : h ≤ 3*A^3*t) (h₄ : |J| ≤ 4*A^4*t) (h₅ : T ≤ A*t) :
    p ≤ 250000*A^11*t^3 := by
  have hA : 0 < A := by omega
  have hf' := midpoint_identity hf he hj
  have hpos : 0 < 3*h*p-J := by
    linarith only [hj,show 0 < h*p by positivity, show 0 < T*Q by positivity]
  have hle : 3*h*p-J ≤ 4*h*p := by linarith only [hj,h₂]
  have hK : 1 ≤ m*T^3*B-169*h^2*T*Q+338*h^2*J := by
    have hu : 0 < (m*T^3*B-169*h^2*T*Q+338*h^2*J)*p^2 := by rw [hf']; positivity
    have hh' := pos_of_mul_pos_left hu (sq_nonneg p)
    omega
  have u := mul_le_mul_of_nonneg_right hK (sq_nonneg p)
  rw [hf', one_mul] at u
  have b1 := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ T^3 by positivity)
  have b2 := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 28561*T^2 by positivity)
  have b3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT.le h₅ 2)
    (show 0 ≤ 57122*h*p by positivity)
  have b4 := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ 57122*p*(A*t)^2 by positivity)
  have b5 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by decide : 5 ≤ 11))
    (show 0 ≤ 171366*p*t^3 by positivity)
  have v1 := pow_le_pow_left₀ (abs_nonneg J) h₄ 2
  rw [sq_abs] at v1
  have v2 := mul_le_mul hle v1 (sq_nonneg J) (by positivity)
  have v3 := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ 4*p*(4*A^4*t)^2 by positivity)
  apply le_of_mul_le_mul_right _ hp
  linarith only [u,b1,b2,b3,b4,b5,v2,v3,show 0 < p*A^11*t^3 by positivity]

private theorem geometry {p Q t D a b c d A : ℤ}
    (hq : 0 < Q) (ht : 0 < t)
    (ha : 0 < a) (hc : 0 < c) (hbA : |b| ≤ A) (hdA : |d| ≤ A)
    (hD : 5*A < D)
    (hP : a*p-b = t*D) (hQ : D ∣ c*Q-d) (hne : c*Q ≠ d) :
    ∃ h J : ℤ, 0 < h ∧ h*p=c*t*Q+J ∧ |J| ≤ A*(h+t) ∧
                    h*p ≤ 2*t*(c*Q) ∧ c*t*Q ≤ 2*h*p := by
  obtain ⟨H,hH⟩ := hQ
  obtain ⟨hb1,hb2⟩ := abs_le.mp hbA
  obtain ⟨hd1,hd2⟩ := abs_le.mp hdA
  have hA := (abs_nonneg b).trans hbA
  have hD0 : 0 < D := by omega
  have hHp : 0 < H := by
    by_contra! h
    rcases h.lt_or_eq with h|h
    · have hhh := mul_le_mul_of_nonneg_left (show H ≤ -1 by omega) hD0.le
      linarith only [hH,hd2,hD,hhh,hA,show 0 < c*Q by positivity]
    · rw [h,mul_zero] at hH
      omega
  have hle : H ≤ a*H := le_mul_of_one_le_left hHp.le (by omega)
  let J := b*H-t*d
  have he : a*H*p = c*t*Q+J := by
    unfold J
    linear_combination H*hP - t*hH
  have hv : |J| ≤ A*(H+t) := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos hHp,abs_of_pos ht,mul_add,mul_comm A t]
    exact add_le_add (mul_le_mul_of_nonneg_right hbA hHp.le)
      (mul_le_mul_of_nonneg_left hdA ht.le)
  have hcq : 2*|J| ≤ c*t*Q := by
    have h₁ := le_mul_of_one_le_left hHp.le (show 1 ≤ t by omega)
    have h₂ := le_mul_of_one_le_right ht.le (show 1 ≤ H by omega)
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hA
    have h₄ := mul_le_mul_of_nonneg_right hD (show 0 ≤ t*H by positivity)
    have h₅ := mul_le_mul_of_nonneg_left hd1 ht.le
    have h₆ := mul_le_mul_of_nonneg_left h₂ hA
    have hh := congrArg (fun x : ℤ => t*x) hH
    linarith only [hv,h₃,h₄,h₅,h₆,hh,show 0 < t*H by positivity]
  refine ⟨a*H,J,by positivity,he,?_,?_,?_⟩
  · exact hv.trans (mul_le_mul_of_nonneg_left (add_le_add hle (le_refl t)) hA)
  · linarith only [hcq,he,le_abs_self J,abs_nonneg J]
  · linarith only [hcq,he,neg_le_abs J]

private theorem ratios {n i j : ℕ} (hi : i ≤ 2) (hj : j ≤ n) :
    let U : ℤ := 13*29^n
    let Q : ℤ := 13^i * 29^j
    (∃ R : ℤ, 0 < R ∧ R*Q^2 = 169*U^2) ∧
       ((∃ R : ℤ, 0 < R ∧ R*Q^3 = 28561*U^2) ∨
        (∃ B : ℤ, 0 < B ∧ B*U^2 = 169*Q^3 ∧ B ≤ 28561*Q)) := by
  intro U Q
  have he : Q^2 = 13^(2*i)*29^(2*j) := by
    unfold Q
    rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm i 2,Nat.mul_comm j 2]
  have hu : U^2 = 13^2*29^(2*n) := by
    unfold U
    rw [mul_pow,← pow_mul,Nat.mul_comm n 2]
  have he3 : Q^3 = 13^(3*i)*29^(3*j) := by
    unfold Q
    rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm i 3,Nat.mul_comm j 3]
  constructor
  · refine ⟨13^(4-2*i)*29^(2*n-2*j),by positivity,?_⟩
    rw [he,hu,mul_mul_mul_comm,← pow_add,← pow_add,
        Nat.sub_add_cancel (by omega : 2*i ≤ 4), Nat.sub_add_cancel (by omega : 2*j ≤ 2*n)]
    ring
  rcases le_total (3*j) (2*n) with h|h
  · left
    refine ⟨13^(6-3*i)*29^(2*n-3*j),by positivity,?_⟩
    rw [he3,hu,mul_mul_mul_comm,← pow_add,← pow_add,
        Nat.sub_add_cancel (by omega : 3*i ≤ 6), Nat.sub_add_cancel h]
    ring
  · right
    refine ⟨13^(3*i)*29^(3*j-2*n),by positivity,?_,?_⟩
    · rw [he3,hu,mul_mul_mul_comm,← pow_add (29:ℤ),Nat.sub_add_cancel h]
      ring
    · unfold Q
      have hh := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 29)
        (show 3*j-2*n ≤ j by omega)
      have hd : (13:ℤ)^(3*i) ≤ 28561*13^i := by
        interval_cases i <;> norm_num
      rw [← mul_assoc]
      exact mul_le_mul hd hh (by positivity) (by positivity)

/-- Rational coefficients are allowed. The index is taken in ap−b.
The first alternative depends on the cofactor and the second on t³. -/
theorem midpoint_bound {p m A t a b c d D : ℤ} {n i j : ℕ}
    (hi : i ≤ 2) (hj : j ≤ n) (hp : 0 < p)
    (hf : m*p^2 = 1+169*841^n)
    (ha : 0 < a) (hc : 0 < c) (hb : b ≠ 0) (hred : ¬ (2 ∣ a ∧ 2 ∣ b))
    (haA : a ≤ A) (hbA : |b| ≤ A) (hcA : c ≤ A) (hdA : |d| ≤ A)
    (ht : 0 < t) (hP : a*p-b = t*D) (hQ : D ∣ c*(13^i*29^j)-d)
    (hne : c*(13^i*29^j) ≠ d) :
    p ≤ 300000*m*A^5*t ∨ p ≤ 250000*A^11*t^3 := by
  let Q : ℤ := 13^i * 29^j
  let U : ℤ := 13*29^n
  have hA : 1 ≤ A := by omega
  have hA0 : 0 < A := by omega
  have hm : 0 < m := pos_of_mul_pos_left
    (show 0 < m*p^2 by rw [hf]; positivity) (sq_nonneg p)
  have hq : 0 < Q := by unfold Q; positivity
  have he : m*p^2 = 1+U^2 := by
    unfold U
    rw [hf,mul_pow,← pow_mul,Nat.mul_comm n 2,pow_mul]
    norm_num
  have hpd : D ∣ a*p-b := by rw [hP]; exact dvd_mul_left _ _
  obtain ⟨hl,hu⟩ := coefficient hm ha haA hb hbA (residue _ _ _ _ _ hf hred)
  have hma : A ≤ m*A^5 :=
    (show A ≤ A^5 by simpa using pow_le_pow_right₀ hA (by decide : 1 ≤ 5)).trans
      (le_mul_of_one_le_left (by positivity) (by omega))
  by_cases hD : D ≤ 200000*m*A^5
  · left
    have h₁ := mul_le_mul_of_nonneg_left hD ht.le
    have h₂ := le_mul_of_one_le_left hp.le (show 1 ≤ a by omega)
    have h₃ := le_mul_of_one_le_right (show 0 ≤ m*A^5 by positivity)
      (show 1 ≤ t by omega)
    linarith only [h₁,h₂,h₃,hma,hP,(abs_le.mp hbA).2, hA0]
  have hD' := lt_of_not_ge hD
  obtain ⟨h,J,hh,eq,bJ,hlo,hhi⟩ :=
    geometry hq ht ha hc hbA hdA (by linarith only [hD',hma,hA]) hP hQ hne
  obtain ⟨⟨R2,h2,e2⟩,h3⟩ := ratios hi hj
  right
  rcases h3 with ⟨R3,h3,e3⟩|⟨B,hB,eB,Bq⟩
  · have h₁ : (c*Q)^3 ≤ 2*A^7*p^2 :=
      small_power (k := 3) (by decide) hm ha hc (by decide : (0:ℤ) < 28561) (by decide)
        h3 hq haA hcA hdA hl hu hD' he e3 hpd hQ
    have h₂ := pow_le_pow_left₀ hp.le
      ((le_mul_of_one_le_left hp.le (show 1 ≤ h by omega)).trans hlo) 3
    rw [mul_pow] at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (2*t)^3 by positivity)
    have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (by decide : 7 ≤ 11))
      (show 0 ≤ t^3*p^2 by positivity)
    apply le_of_mul_le_mul_right _ (show 0 < p^2 by positivity)
    linarith only [h₂,h₃,h₄,show 0 < A^11*t^3*p^2 by positivity]
  · have h₁ : (c*Q)^2 ≤ 2*A^6*p^2 :=
      small_power (k := 2) (by decide) hm ha hc (by decide : (0:ℤ) < 169) (by decide)
        h2 hq haA hcA hdA hl hu hD' he e2 hpd hQ
    have h₂ := pow_le_pow_left₀ (show 0 ≤ h*p by positivity) hlo 2
    rw [mul_pow h, mul_pow (2*t)] at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (2*t))
    have h₄ : h ≤ 3*A^3*t := by
      by_contra! hbig
      have hh' := pow_le_pow_left₀ (show 0 ≤ 3*A^3*t by positivity) hbig.le 2
      have hx := mul_le_mul_of_nonneg_right hh' (sq_nonneg p)
      linarith only [h₂,h₃,hx,show 0 < A^6*t^2*p^2 by positivity]
    have h₅ : |J| ≤ 4*A^4*t := by
      have hw := mul_le_mul_of_nonneg_left h₄ hA0.le
      have hv := mul_le_mul_of_nonneg_right (show A ≤ A^4 by
        simpa using pow_le_pow_right₀ hA (by decide : 1 ≤ 4)) ht.le
      linarith only [bJ,hw,hv]
    exact index_from_cube hp (by positivity : 0 < c*t) hq hh hB hA ht he eB
      eq Bq hhi h₄ h₅ (mul_le_mul_of_nonneg_right hcA ht.le)

private theorem remove_m {x p m A t : ℤ} (hx : 0 < x)
    (hp : 0 < p) (hA : 1 ≤ A) (ht : 0 < t)
    (hF : m*p^2 = 1+169*x^2) (hs : x^3 ≤ p^4)
    (hb : p ≤ 300000*m*A^5*t ∨ p ≤ 250000*A^11*t^3) :
    p ≤ (51000000*A^5*t)^3 := by
  have ha : 0 < A := by omega
  rcases hb with hb|hb
  · have hm : 0 < m := pos_of_mul_pos_left
      (show 0 < m*p^2 by rw [hF]; positivity) (sq_nonneg p)
    have h₁ : m*p^2 ≤ 170*x^2 := by
      linarith only [hF,one_le_pow₀ (n := 2) (show 1 ≤ x by omega)]
    have h₂ := pow_le_pow_left₀ (show 0 ≤ m*p^2 by positivity) h₁ 3
    have h₃ := pow_le_pow_left₀ (show 0 ≤ x^3 by positivity) hs 2
    have h₄ : m^3 ≤ 170^3*p^2 := by
      apply le_of_mul_le_mul_right _ (show 0 < p^6 by positivity)
      linarith only [h₂,h₃]
    have h₅ := pow_le_pow_left₀ hp.le hb 3
    have h₆ := mul_le_mul_of_nonneg_right h₄
      (show 0 ≤ (300000*A^5*t)^3 by positivity)
    apply le_of_mul_le_mul_right _ (show 0 < p^2 by positivity)
    linarith only [h₅,h₆]
  · have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (by decide : 11 ≤ 15))
      (show 0 ≤ t^3 by positivity)
    linarith only [hb,h₁,show 0 < A^15*t^3 by positivity]

/-- At the benchmark scale the index is at least p^(1/3)/(51000000 A^5),
hence at least 29^(n/4)/(51000000 A^5). No primality is needed. -/
theorem midpoint_benchmark {p m A t a b c d D : ℤ} {n i j : ℕ}
    (hi : i ≤ 2) (hj : j ≤ n) (hp : 0 < p)
    (hf : m*p^2 = 1+169*841^n) (hs : (29^n)^3 ≤ p^4)
    (ha : 0 < a) (hc : 0 < c) (hb : b ≠ 0) (hred : ¬ (2 ∣ a ∧ 2 ∣ b))
    (haA : a ≤ A) (hbA : |b| ≤ A) (hcA : c ≤ A) (hdA : |d| ≤ A)
    (ht : 0 < t) (hP : a*p-b = t*D) (hQ : D ∣ c*(13^i*29^j)-d)
    (hne : c*(13^i*29^j) ≠ d) :
    p ≤ (51000000*A^5*t)^3 ∧ 29^n ≤ (51000000*A^5*t)^4 := by
  have hF : m*p^2 = 1+169*(29^n)^2 := by
    rw [←pow_mul,Nat.mul_comm n 2,pow_mul]
    exact hf
  have h := midpoint_bound hi hj hp hf ha hc hb hred haA hbA hcA hdA ht hP hQ hne
  have hA : 0 < A := by omega
  have he := remove_m (by positivity) hp (by omega) ht hF hs h
  refine ⟨he,?_⟩
  by_contra! hbad
  have h₁ := pow_lt_pow_left₀ hbad (by positivity) (show 3 ≠ 0 by decide)
  have h₂ := pow_le_pow_left₀ hp.le he 4
  linarith only [hs,h₁,h₂]

end MidpointIndex

#print axioms MidpointIndex.midpoint_identity
#print axioms MidpointIndex.midpoint_bound
#print axioms MidpointIndex.midpoint_benchmark
