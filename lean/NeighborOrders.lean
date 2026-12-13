import PellQuotient

/-!
For F_n = 1 + 169 · 841^n = m p², bound the index of a common divisor of
p ± 1 and Q ± 1 where Q is a nontrivial divisor of F_n − 1. Both signs
are free, and p may be composite. The final theorem gives the explicit
power saving at the benchmark threshold.
-/

namespace NeighborOrders

private theorem k_nonzero {m t H L Q k : ℤ}
    (hm : 10 ≤ m) (ht : 0 < t) (hH : 0 < H)
    (w : m*t^2 + H*L = 2*t*(H+L))
    (h : k = m*t^2-H*L) (hq : Q*k = m*(H-t)^2-H^2) : k ≠ 0 := by
  intro hk
  have prod : H*L = m*t^2 := by linarith
  have sum : H+L = m*t := by
    apply mul_left_cancel₀ (ne_of_gt ht)
    linarith
  have a : m*t*(H-t) = H^2 := by
    linear_combination -H * sum + prod
  have b : m*(H-t)^2 = H^2 := by rw [hk,mul_zero] at hq; linarith
  have c : m*(H-t)*(2*t-H) = 0 := by linear_combination a - b
  have d : H-t ≠ 0 := by
    intro hd
    rw [hd,pow_two,mul_zero,mul_zero] at b
    nlinarith only [hH,b]
  have e : 2*t-H = 0 :=
    (mul_eq_zero.mp c).resolve_left (mul_ne_zero (by omega) d)
  have f : H = 2*t := by omega
  rw [f] at b
  have g : (m-4)*t^2 = 0 := by linear_combination b
  have hm4 : 0 < m-4 := by omega
  exact (ne_of_gt (show 0 < (m-4)*t^2 by positivity)) g

private theorem final_step {m t D H L Q Y k : ℤ}
    (hm : 10 ≤ m) (ht : 0 < t) (hH : 0 < H) (hL : 0 < L)
    (hD : 4*m*t^2+1 < |D|) (hQ : Q = 1+D*H)
    (w : m*t^2 + H*L = 2*t*(H+L)) (h : k = m*t^2-H*L)
    (hq : Q*k = m*(H-t)^2-H^2) (hr : Y*k = (m*t-L)^2-m*t^2) :
    False := by
  have hm0 : 0 < m := by omega
  have hmt : 0 < m*t^2 := by positivity
  have ht1 : 1 ≤ t^2 := by nlinarith only [show 1 ≤ t by omega]
  have hu : 4*m*t^2*H < |Q| := by
    have hc := mul_lt_mul_of_pos_right hD hH
    have hd : |D| * H ≤ |Q|+1 := by
      have e : D*H = Q-1 := by omega
      have a := abs_sub Q 1
      rwa [← e,abs_mul, abs_of_pos hH, abs_one] at a
    linarith only [hc, hd, show 1 ≤ H by omega]
  have knz := k_nonzero hm ht hH w h hq
  have hqk : 4*m*t^2*H * |k| < |m*(H-t)^2-H^2| := by
    rw [← hq, abs_mul]
    exact mul_lt_mul_of_pos_right hu (abs_pos.mpr knz)
  have hk : 1 ≤ |k| := by have := abs_pos.mpr knz; omega
  have hq0 := (le_mul_of_one_le_right (by positivity) hk).trans_lt hqk
  have h1 : 2*t < H := by
    by_contra! hsmall
    have hsq : (H-t)^2 ≤ t^2 := by nlinarith only [hsmall,hH]
    have hm1 := mul_le_mul_of_nonneg_left hsq hm0.le
    have hv : H^2 ≤ 4*t^2 := by nlinarith only [hsmall,hH]
    have hm2 := mul_le_mul_of_nonneg_right hm (sq_nonneg t)
    have h3 := le_mul_of_one_le_right (show 0 ≤ 4*m*t^2 by positivity)
      (show 1 ≤ H by omega)
    rw [lt_abs] at hq0
    rcases hq0 with a|a <;>
      linarith only [a,h3,hm1,hm2,hv,hmt,mul_nonneg hm0.le (sq_nonneg (H-t)),sq_nonneg H]
  have h2 : L < 2*t := by
    by_contra! hl
    have z := mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr hl)
    have hm4 : 0 < m-4 := by omega
    have u : 0 < (m-4)*t^2 := by positivity
    linarith only [z,u,w]
  have bound : 4*t^2 * |k| < H := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ m*H by positivity)
    have hsq : (H-t)^2 ≤ H^2 := by nlinarith only [h1,ht]
    have hm1 := mul_le_mul_of_nonneg_left hsq hm0.le
    have hm2 := mul_le_mul_of_nonneg_right hm (sq_nonneg H)
    rw [lt_abs] at hqk
    rcases hqk with z|z <;>
      linarith only [z,hm1,hm2,sq_nonneg H,mul_nonneg hm0.le (sq_nonneg (H-t))]
  have big : 4*t^2 < H := lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) hk) bound
  have small : |k| < H := lt_of_le_of_lt
    (le_mul_of_one_le_left (abs_nonneg k) (by linarith only [ht1])) bound
  rw [abs_lt] at small
  have eq : L = t := by
    rcases lt_trichotomy L t with hl|hl|hl
    · have z := mul_le_mul_of_nonneg_left (show L+1 ≤ t by omega) hH.le
      linarith only [h,w,z,small.2,hH,mul_pos ht hL]
    · exact hl
    · have z := mul_le_mul_of_nonneg_left (show t+1 ≤ L by omega) hH.le
      linarith only [hH,h,w,z,small.1,big,mul_le_mul_of_nonneg_left h2.le ht.le]
  rw [eq] at h w hr
  have kval : k = 2*t^2 := by linarith only [h,w]
  rw [kval] at hr
  have e : 2*Y = (m-1)^2 - m := by
    apply mul_right_cancel₀ (ne_of_gt (show 0 < t^2 by positivity))
    linear_combination hr
  have parity : ∃ a : ℤ, m = 2*a ∨ m = 2*a+1 := ⟨m/2, by omega⟩
  rcases parity with ⟨a, ha|ha⟩ <;> rw [ha] at e <;> ring_nf at e <;> omega

private theorem congruence {m t D H L Q Y e T : ℤ}
    (hQ : Q = 1+D*H) (hY : Y = m-1+D*L)
    (hF : m*(t*D+e)^2 = 1+Q*Y)
    (he : e^2 = 1) (dQ : T ∣ Q) (dY : T ∣ Y) :
    T ∣ m*t^2+H*L-2*e*t*(H+L) := by
  let W := m*t^2+H*L-2*e*t*(H+L)
  have hc : D^2*W =
      Q*(2*Y+1-m-2*e*t*D) - Y*(1+2*e*t*D) := by
    unfold W
    linear_combination hF - m * he - (D*L - 2*e*t*D) * hQ -
      (Q-1-2*e*t*D) * hY
  have hd : T ∣ D^2*W := by
    rw [hc]
    exact dvd_sub (dvd_mul_of_dvd_left dQ _) (dvd_mul_of_dvd_left dY _)
  have heq : H^2*(D^2*W) - Q*((Q-2)*W) = W := by rw [hQ]; ring
  change T ∣ W
  exact heq ▸ dvd_sub (dvd_mul_of_dvd_right hd (H^2)) (dvd_mul_of_dvd_left dQ ((Q-2)*W))

private theorem k_equations {m t D H L Q Y : ℤ}
    (hQ : Q = 1+D*H) (hY : Y = m-1+D*L)
    (hF : m*(t*D+1)^2 = 1+Q*Y) (hD : D ≠ 0) :
    Q*(m*t^2-H*L) = m*(H-t)^2-H^2 ∧
    Y*(m*t^2-H*L) = (m*t-L)^2-m*t^2 := by
  have E : D*(m*t^2-H*L) = H*(m-1)+L-2*m*t := by
    apply mul_left_cancel₀ hD
    linear_combination hF + Y*hQ + (1+D*H)*hY
  constructor
  · rw [hQ]
    linear_combination H * E
  · rw [hY]
    linear_combination L * E

private theorem bounds {m t D H L Q Y e : ℤ}
    (hm : 10 ≤ m) (ht : 0 < t) (hD : 3*m < |D|) (hH : 0 < H) (hL : 0 < L)
    (hQ : Q = 1+D*H) (hY : Y = m-1+D*L)
    (hF : m*(t*D+e)^2 = 1+Q*Y)
    (hprod : 0 < Q*Y) (he : e = 1 ∨ e = -1) :
    |D| ≤ |Q| + 1 ∧ |D| ≤ |Y| + m ∧
    -(52*m*t^3) < m*t^2+H*L-2*e*t*(H+L) ∧
    m*t^2+H*L-2*e*t*(H+L) < 52*m*t^3 := by
  have hm0 : 0 < m := by omega
  have Qb : |D| * H ≤ |Q| + 1 := by
    have hu := abs_sub Q 1
    rwa [show Q - 1 = D*H by omega, abs_mul, abs_of_pos hH, abs_one] at hu
  have Yb : |D| * L ≤ |Y| + (m-1) := by
    have hu := abs_sub Y (m-1)
    rwa [show Y - (m-1) = D*L by omega, abs_mul, abs_of_pos hL,
      abs_of_pos (show 0 < m-1 by omega)] at hu
  have h1 := le_mul_of_one_le_right (abs_nonneg D) (show 1 ≤ H by omega)
  have h2 := le_mul_of_one_le_right (abs_nonneg D) (show 1 ≤ L by omega)
  refine ⟨by omega,by omega,?_⟩
  have hD0 : 0 < |D| := by omega
  have he1 : (t*D+e)^2 ≤ 4*t^2*D^2 := by
    have htD : 1 ≤ |t*D| := by
      rw [abs_mul, abs_of_pos ht]
      exact (show 1 ≤ t by omega).trans (le_mul_of_one_le_right ht.le (by omega))
    rw [le_abs] at htD
    rcases htD with h|h <;> rcases he with he|he <;> rw [he] <;> nlinarith only [h]
  have prod : H*L ≤ 16*m*t^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hD0 2)
    have h3 := mul_le_mul (show |D| * H ≤ 2 * |Q| by omega)
      (show |D| * L ≤ 2 * |Y| by omega) (by positivity) (by positivity)
    rw [mul_mul_mul_comm 2, ← abs_mul, abs_of_pos hprod] at h3
    rw [mul_mul_mul_comm,← pow_two,sq_abs] at h3
    rw [sq_abs]
    linarith only [h3,hF,mul_le_mul_of_nonneg_left he1 hm0.le]
  have s : H+L ≤ 17*m*t^2 := by
    have h3 := mul_nonneg (show 0 ≤ H-1 by omega) (show 0 ≤ L-1 by omega)
    have h4 : 1 ≤ m*t^2 := by
      have : 0 < m*t^2 := by positivity
      omega
    linarith only [h3,h4,prod]
  have mt := mul_le_mul_of_nonneg_left s ht.le
  have mt3 : m*t^2 ≤ m*t^3 := by
    linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ t by omega)
      (show 0 ≤ m*t^2 by positivity)]
  have mt0 : 0 < m*t^2 := by positivity
  have hl := mul_pos hH hL
  have hsum : 0 < t*(H+L) := by positivity
  rcases he with he|he <;> rw [he] <;> constructor <;>
    linarith only [mt,mt3,mt0,prod,hl,hsum]

private theorem small_multiple {T W : ℤ} (d : T ∣ W) (h1 : -T < W) (h2 : W < T) :
    W = 0 := by
  obtain ⟨a, ha⟩ := d
  have hp : 0 < T := by omega
  rcases lt_trichotomy a 0 with h|h|h
  · have := mul_le_mul_of_nonneg_left (show a ≤ -1 by omega) hp.le
    linarith
  · rw [ha,h,mul_zero]
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) hp.le
    linarith

/-- The factor 169 only enters as the allowed ratio between the smaller factor
and a divisor common to the two factors. Here D, Q, Y have already been signed. -/
private theorem short_rep {m t D H L Q Y e T : ℤ}
    (hm : 10 ≤ m) (ht : 0 < t) (hD : 9000*m*t^3 < |D|)
    (hH : 0 < H) (hL : 0 < L)
    (hQ : Q = 1+D*H) (hY : Y = m-1+D*L)
    (hF : m*(t*D+e)^2 = 1+Q*Y) (hprod : 0 < Q*Y)
    (he : e = 1 ∨ e = -1)
    (dQ : T ∣ Q) (dY : T ∣ Y) (hT : |Q| ≤ 169*T ∨ |Y| ≤ 169*T) :
    False := by
  have hm0 : 0 < m := by omega
  have hmt : m ≤ m*t^3 := le_mul_of_one_le_right hm0.le
    (one_le_pow₀ (show 1 ≤ t by omega))
  have hD1 : 3*m < |D| := by linarith
  have hD2 : 4*m*t^2+1 < |D| := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show 1 ≤ t by omega)
      (by decide : 2 ≤ 3)) hm0.le
    linarith
  have hD0 := abs_pos.mp (show 0 < |D| by omega)
  obtain ⟨hb1,hb2,hlo,hhi⟩ := bounds hm ht hD1 hH hL hQ hY hF hprod he
  have hb : 52*m*t^3 < T := by rcases hT with hT|hT <;> linarith
  have he2 : e^2 = 1 := by rcases he with he|he <;> rw [he] <;> norm_num
  have hw := small_multiple (congruence hQ hY hF he2 dQ dY)
    (lt_trans (neg_lt_neg hb) hlo) (hhi.trans hb)
  rcases he with he|he
  · rw [he] at hF hw
    obtain ⟨hq,hr⟩ := k_equations hQ hY hF hD0
    exact final_step hm ht hH hL hD2 hQ (by linarith only [hw]) rfl hq hr
  · rw [he] at hw
    linarith only [hw,mul_pos hH hL,show 0 < m*t^2 by positivity,
      show 0 < t*(H+L) by positivity]

/-- A common divisor T controls either Q or Y. This version allows arbitrary
positive factors Q,Y and handles both choices of sign in each difference. -/
theorem signed_divisor {m t D p Q Y s e T : ℤ}
    (hm : 10 ≤ m) (ht : 0 < t)
    (hQ : 1 < Q) (hY : 0 < Y) (hne : m ≠ 1+Y)
    (hF : m*p^2 = 1+Q*Y)
    (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1)
    (hp : p-e = t*D) (hd : D ∣ Q-s)
    (dQ : T ∣ Q) (dY : T ∣ Y) (hT : Q ≤ 169*T ∨ Y ≤ 169*T) :
    p ≤ 10000*m*t^4 := by
  by_contra! hbig
  have hm0 : 0 < m := by omega
  have hD : 9000*m*t^3 < D := by
    apply lt_of_mul_lt_mul_left _ ht.le
    have hu : 1 ≤ m*t^4 := by
      have : 0 < m*t^4 := by positivity
      omega
    rcases he with he|he <;> linarith only [hu,hbig,hp,he]
  have hmD : m < D := by
    have hv := le_mul_of_one_le_right hm0.le (one_le_pow₀ (n := 3) (show 1 ≤ t by omega))
    linarith
  have hD0 : 0 < D := by omega
  obtain ⟨H,h⟩ := hd
  have hu : 0 < H := by
    by_contra! h0
    have := mul_nonpos_of_nonneg_of_nonpos hD0.le h0
    omega
  have hsq : s^2 = 1 := by rcases hs with hs|hs <;> rw [hs] <;> norm_num
  have he2 : e^2 = 1 := by rcases he with he|he <;> rw [he] <;> norm_num
  let L := s*((t*D+2*e)*m*t - Y*H)
  have hy : Y = s*(m-1)+D*L := by
    have fp : m*(t*D+e)^2 = 1+Q*Y := by rw [← hp]; simpa using hF
    unfold L
    linear_combination -s * fp + m*s*he2 - (s*Y)*h - Y*hsq
  have hv : 0 < L := by
    by_contra! h0
    rcases h0.lt_or_eq with hn|hz
    · have hneg := mul_le_mul_of_nonneg_left (show L ≤ -1 by omega) hD0.le
      rcases hs with hs|hs <;> rw [hs] at hy <;> linarith
    · rw [hz,mul_zero] at hy
      rcases hs with hs|hs <;> rw [hs] at hy <;> norm_num at hy <;> omega
  have hprod : s*Q * (s*Y) = Q*Y := by rw [mul_mul_mul_comm,← pow_two,hsq,one_mul]
  have habs : |s| = 1 := by rcases hs with hs|hs <;> rw [hs] <;> norm_num
  refine short_rep (D := s*D) (Q := s*Q) (Y := s*Y) (e := s*e) (T := T)
    hm ht ?_ hu hv ?_ ?_ ?_ ?_ ?_ (dvd_mul_of_dvd_right dQ _)
    (dvd_mul_of_dvd_right dY _) ?_
  · rwa [abs_mul,habs,one_mul,abs_of_pos hD0]
  · linear_combination s*h + hsq
  · linear_combination s*hy + (m-1)*hsq
  · rw [show t*(s*D)+s*e = s*p by linear_combination -s*hp,
        mul_pow,hsq,one_mul,hprod,hF]
  · rw [hprod]
    positivity
  · rcases hs with hs|hs <;> rcases he with he|he <;> rw [hs,he] <;> norm_num
  · rwa [abs_mul,habs,one_mul,abs_of_pos (show 0 < Q by omega),abs_mul,habs,
          one_mul,abs_of_pos hY]

private theorem residue24 {m p : ℤ} {n : ℕ} (h : m*p^2 = 1+169*841^n) :
    (m : ZMod 24) = 2 := by
  have hh := congrArg (fun z : ℤ => (z : ZMod 24)) h
  push_cast at hh
  rw [show (841 : ZMod 24) = 1 by decide, one_pow, mul_one,
    show (1+169 : ZMod 24) = 2 by decide] at hh
  exact (show ∀ x y : ZMod 24, x*y^2 = 2 → x = 2 by decide) _ _ hh

private theorem residue_square (b k : ℕ)
    (h : (13 : ZMod 24)^b * 29^k = 1) :
    ∃ x : ℤ, 0 < x ∧ (13 : ℤ)^b*29^k = x^2 := by
  have h13 : (13 : ZMod 24)^2 = 1 := by decide
  have h29 : (29 : ZMod 24)^2 = 1 := by decide
  rcases Nat.even_or_odd b with ⟨i,hi⟩|⟨i,hi⟩ <;>
    rcases Nat.even_or_odd k with ⟨j,hj⟩|⟨j,hj⟩
  · refine ⟨13^i * 29^j,by positivity,?_⟩
    rw [hi,hj,pow_add,pow_add]
    ring
  all_goals
    rw [hi,hj] at h
    simp only [← two_mul, pow_add, pow_mul, h13, h29, one_pow, pow_one, one_mul,
      mul_one] at h
    exfalso
    revert h
    decide

private theorem cofactor {m p : ℤ} {n : ℕ}
    (hn : 0 < n) (hp : 0 < p) (h : m*p^2 = 1+169*841^n) :
    10 ≤ m ∧ ∀ (b k : ℕ), (13 : ℤ)^b*29^k < 169*841^n →
      m ≠ 1+13^b*29^k := by
  have hm : 0 < m := pos_of_mul_pos_left (h.symm ▸
    (by positivity : 0 < 1+(169:ℤ)*841^n)) (sq_nonneg p)
  have hc := residue24 h
  have hex : ∀ (b k : ℕ), (13 : ℤ)^b*29^k < 169*841^n →
      m ≠ 1+13^b*29^k := by
    intro b k hlt heq
    have hu := congrArg (fun z : ℤ => (z : ZMod 24)) heq
    push_cast at hu
    rw [hc,show (2 : ZMod 24) = 1+1 by decide] at hu
    obtain ⟨x,hx,he⟩ := residue_square b k (add_left_cancel hu.symm)
    have hxl : x < 13*29^n := by
      have hysq : (13*(29:ℤ)^n)^2 = 169*841^n := by
        rw [mul_pow,← pow_mul,Nat.mul_comm n 2,pow_mul]
        norm_num
      rw [he,← hysq] at hlt
      by_contra! hbad
      exact hlt.not_ge (pow_le_pow_left₀ (by positivity) hbad 2)
    apply PellQuotient.no_smaller_x (z:=1) hm hp (by decide)
      hn hx hxl h
    rw [one_pow,mul_one,heq,he]
  refine ⟨?_,hex⟩
  have hv := hex 0 0 (by
    simp only [pow_zero,mul_one]
    have := one_le_pow₀ (n := n) (show (1:ℤ) ≤ 841 by decide)
    linarith)
  norm_num at hv
  have he : (24:ℤ) ∣ m-2 := by
    change ((24 : ℕ) : ℤ) ∣ m-2
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hc,sub_self]
  omega

/-- Both signs are free. Every factor of 169·841^n greater than one is of
the displayed form for 0 ≤ a ≤ 2 and 0 ≤ j ≤ 2n. We may choose D to be
any common divisor and t the complementary factor of p−e. -/
theorem neighbor_bound {m p t D e s : ℤ} {n a j : ℕ}
    (hn : 0 < n) (hp : 0 < p) (hF : m*p^2 = 1+169*841^n)
    (ha : a ≤ 2) (hj : j ≤ 2*n) (hpos : 1 < (13:ℤ)^a*29^j)
    (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1)
    (ht : 0 < t) (hP : p-e = t*D) (hd : D ∣ 13^a*29^j-s) :
    p ≤ 10000*m*t^4 := by
  let Q : ℤ := 13^a*29^j
  let b := 2-a
  let k := 2*n-j
  let Y : ℤ := 13^b*29^k
  let T : ℤ := 29^(min j k)
  have hY : 0 < Y := by unfold Y; positivity
  have E : Q*Y = 169*841^n := by
    unfold Q Y
    rw [mul_mul_mul_comm,← pow_add,← pow_add,
        show a+b = 2 by unfold b; omega,show j+k = 2*n by unfold k; omega,pow_mul]
    norm_num
  have hy : Y < 169*841^n := by
    rw [← E]
    exact lt_mul_of_one_lt_left hY hpos
  obtain ⟨hm,hne⟩ := cofactor hn hp hF
  apply signed_divisor (T := T) hm ht hpos hY (hne b k hy) (by rwa [E]) hs he hP hd
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (min_le_left _ _)) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (min_le_right _ _)) _
  · rcases le_total j k with h|h
    · left
      unfold T
      rw [min_eq_left h]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 13) ha) (by positivity)
    · right
      unfold Y T
      rw [min_eq_right h]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 13) (show b ≤ 2 by unfold b; omega))
        (by positivity)

private theorem eliminate_cofactor {m p t x : ℤ}
    (hp : 0 < p) (ht : 0 < t) (hx : 0 < x)
    (hF : m*p^2 = 1+169*x^2) (hsize : x^3 ≤ p^4) (hbound : p ≤ 10000*m*t^4) :
    x ≤ 1700000^4*t^16 := by
  have hsq : 1 ≤ x^2 := one_le_pow₀ (by omega)
  have he : p^3 ≤ 1700000*x^2*t^4 := by
    have hu := mul_le_mul_of_nonneg_right hbound (sq_nonneg p)
    have hv : m*p^2 ≤ 170*x^2 := by linarith
    have hw := mul_le_mul_of_nonneg_right hv (show 0 ≤ t^4 by positivity)
    linarith only [hu,hw]
  apply le_of_mul_le_mul_left _ (show 0 < x^8 by positivity)
  have h1 := pow_le_pow_left₀ (show 0 ≤ x^3 by positivity) hsize 3
  have h2 := pow_le_pow_left₀ (show 0 ≤ p^3 by positivity) he 4
  linarith only [h1,h2]

/-- At the benchmark scale the index on each neighbor is exponentially large in n. -/
theorem benchmark_index {m p t D e s : ℤ} {n a j : ℕ}
    (hn : 0 < n) (hp : 0 < p) (hF : m*p^2 = 1+169*841^n)
    (ha : a ≤ 2) (hj : j ≤ 2*n) (hpos : 1 < (13:ℤ)^a*29^j)
    (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1)
    (ht : 0 < t) (hP : p-e = t*D) (hd : D ∣ 13^a*29^j-s)
    (hsize : (29^n)^3 ≤ p^4) :
    29^n ≤ 1700000^4*t^16 := by
  have h := neighbor_bound hn hp hF ha hj hpos hs he ht hP hd
  apply eliminate_cofactor hp ht (by positivity) _ hsize h
  rw [← pow_mul,Nat.mul_comm n 2,pow_mul]
  exact hF

#print axioms signed_divisor
#print axioms neighbor_bound
#print axioms benchmark_index

end NeighborOrders
