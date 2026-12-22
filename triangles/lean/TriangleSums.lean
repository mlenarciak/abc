import SharpTriangle

/-!
# Counting triangles by two smaller sums

A primitive 120-degree triangle has two orientations. Each gives a
coprime sum a+b=c with a<b. Their last entries multiply to W+k, where
k is the opposite side. Their radicals multiply to 2 rad(xyW).
It follows that each unordered exception is the image of a coprime
sum with c² ≤ 4W and rad(abc) < c².
-/

namespace TriangleCount

open SharpTriangle
open Triangle (S T Q)
open UniqueFactorizationMonoid

variable {m n p q A B k : ℕ}

private theorem proportional {s t : ℕ} (hA : 0 < A) (hs : 0 < s) (hc : A.Coprime B)
    (he : A*t=B*s) : s / s.gcd t = A ∧ t / s.gcd t = B := by
  obtain ⟨l,hl⟩ := hc.dvd_of_dvd_mul_left (show A ∣ B*s from he ▸ dvd_mul_right A t)
  have ht : t = B*l := by
    apply Nat.eq_of_mul_eq_mul_left hA
    rw [he,hl]
    ring
  have hp := Nat.pos_of_mul_pos_left (hl ▸ hs : 0 < A*l)
  rw [hl,ht,Nat.gcd_mul_right,hc.gcd_eq_one,one_mul,
    Nat.mul_div_cancel _ hp,Nat.mul_div_cancel _ hp]
  exact ⟨rfl,rfl⟩

/-- Recover u=m+n and v=n by reducing the ratio A/(k+B). -/
theorem parametrize (hA : 0 < A) (hB : 0 < B) (hc : A.Coprime B)
    (he : Q A B=k^2) :
    ∃ m n, 0 < m ∧ 0 < n ∧ m.Coprime n ∧ x m n=A ∧ y m n=B := by
  let g := (k+B).gcd A
  let u := (k+B)/g
  let v := A/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hA
  have hu : g*u=k+B := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hv : g*v=A := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hp : 0 < v := Nat.pos_of_mul_pos_left (hv.symm ▸ hA)
  have hq : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  unfold Q at he
  have hlt : v < u := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    rw [hu,hv]
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    nlinarith
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hlt.le
  have em : m+v=u := by omega
  have hmv : m.Coprime v := Nat.coprime_add_self_left.mp (em.symm ▸ hq)
  have he' : A*T u v = B*S u v := by
    have hh : (k+B)^2 = A^2+B*(2*(k+B)+A) := by linarith only [he]
    have ht : T u v + v^2 = u^2 := by
      rw [em.symm,T,Nat.add_sub_cancel]
      ring
    have h₁ : g^2*T u v + A^2 = (k+B)^2 := by
      rw [← hu,← hv,mul_pow,mul_pow,← mul_add,ht]
    have h₂ : g^2*S u v = (2*(k+B)+A)*A := by rw [← hu,← hv,S]; ring
    apply Nat.eq_of_mul_eq_mul_left (show 0 < g^2 by positivity)
    have h₃ : g^2*T u v = B*(2*(k+B)+A) := by omega
    calc
      _ = A*(g^2*T u v) := by ring
      _ = B*(g^2*S u v) := by rw [h₂,h₃]; ring
      _ = _ := by ring
  obtain ⟨h₁,h₂⟩ := proportional hA (by unfold S; positivity) hc he'
  refine ⟨m,v,by omega,hp,hmv,?_⟩
  unfold x y d
  rw [em]
  exact ⟨h₁,h₂⟩

structure Dual (m n p q : ℕ) : Prop where
  hp : 0 < p
  hq : 0 < q
  cp : p.Coprime q
  ep : d m n * p = 3*n
  eq : d m n * q = m
  ed : d m n * d p q = 3

theorem dual (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    ∃ p q, Dual m n p q := by
  by_cases h : 3 ∣ m
  · have hd : d m n=3 := by rw [divisor hc,if_pos h]
    have hn' : ¬3 ∣ n := fun h' => Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) h h' hc
    have cp := (hc.of_dvd_left (Nat.div_dvd_of_dvd h)).symm
    exact ⟨n,m/3,hn,by omega,cp,by rw [hd],by rw [hd,Nat.mul_div_cancel' h],
      by rw [hd,divisor cp,if_neg hn']⟩
  · have hd : d m n=1 := by rw [divisor hc,if_neg h]
    have cp := (Nat.prime_three.coprime_iff_not_dvd.mpr h).mul_left hc.symm
    exact ⟨3*n,m,by positivity,hm,cp,by rw [hd,one_mul],by rw [hd,one_mul],
      by rw [hd,divisor cp,if_pos (dvd_mul_right ..),one_mul]⟩

private theorem xpos (m n : ℕ) : d m n*x m n=(2*m+3*n)*n := by
  have he : d m n*x m n=S (m+n) n := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  rw [he,S]
  ring

private theorem ypos (m n : ℕ) : d m n*y m n=m*(m+2*n) := by
  have he : d m n*y m n=T (m+n) n := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  rw [he,T,Nat.add_sub_cancel]
  ring

theorem Dual.swap (h : Dual m n p q) : x p q = y m n ∧ y p q = x m n := by
  have hd : 0 < d m n := Nat.pos_of_mul_pos_right (show 0<d m n*d p q by rw [h.ed]; decide)
  have he : d m n ^ 2*d p q = 3*d m n := by rw [sq,mul_assoc,h.ed,mul_comm]
  have hpos : 0 < d m n ^ 2*d p q := by rw [he]; positivity
  constructor
  · apply Nat.eq_of_mul_eq_mul_left hpos
    calc
      _ = (2*(d m n*p)+3*(d m n*q))*(d m n*q) := by rw [mul_assoc,xpos]; ring
      _ = 3*(d m n*y m n) := by rw [h.ep,h.eq,ypos]; ring
      _ = _ := by rw [he,mul_assoc]
  · apply Nat.eq_of_mul_eq_mul_left hpos
    calc
      _ = (d m n*p)*(d m n*p+2*(d m n*q)) := by rw [mul_assoc,ypos]; ring
      _ = 3*(d m n*x m n) := by rw [h.ep,h.eq,xpos]; ring
      _ = _ := by rw [he,mul_assoc]

theorem Dual.height (h : Dual m n p q) : W p q=W m n := by
  rw [W,W,h.swap.1,h.swap.2,add_comm]

def c (m n : ℕ) := m+2*n
def G (m n : ℕ) := n*(m+n)*c m n

theorem short (hc : m.Coprime n) : c m n ^ 2 ≤ 4*W m n := by
  have hh := SharpTriangle.height m n
  have ha : d m n ≤ 3 := by rw [divisor hc]; split <;> decide
  have hl := Nat.mul_le_mul_left (W m n) ha
  unfold c
  linarith only [hh,hl,Nat.zero_le (m^2),Nat.zero_le (m*n)]

private theorem Dual.dual_height (h : Dual m n p q) : c p q*d m n = 2*m+3*n := by
  unfold c
  rw [add_mul,mul_assoc,mul_comm p,mul_comm q,h.ep,h.eq,add_comm]

/-- The product of the two sum heights is the perimeter of the triangle. -/
theorem Dual.perimeter (h : Dual m n p q) (hk : Q (x m n) (y m n) = k^2) :
    c m n * c p q = W m n + k := by
  have hd : 0 < d m n := Nat.pos_of_mul_pos_right (show 0<d m n*d p q by rw [h.ed]; decide)
  have he := h.dual_height
  have hk' : d m n * k = m^2+3*m*n+3*n^2 := by
    apply (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
    rw [mul_pow,← hk]
    calc
      _ = Q (d m n * x m n) (d m n * y m n) := by unfold Q; ring
      _ = _ := by rw [xpos,ypos]; unfold Q; ring
  apply Nat.eq_of_mul_eq_mul_right hd
  rw [add_mul, SharpTriangle.height, mul_comm k, hk', mul_assoc, he, c]
  ring

/-- A rational lower bound on 1 + k/W, sufficient for exponent 9/8. -/
theorem Dual.sums_lower (h : Dual m n p q) :
    13 * W m n ≤ 7 * (c m n * c p q) := by
  have hd : 0 < d m n := Nat.pos_of_mul_pos_right (show 0<d m n*d p q by rw [h.ed]; decide)
  have he := h.dual_height
  apply Nat.le_of_mul_le_mul_right _ hd
  rw [mul_assoc, SharpTriangle.height, mul_assoc 7, mul_assoc (c m n), he, c]
  zify
  nlinarith only [sq_nonneg (2*(m:ℤ)-3*n), sq_nonneg (n:ℤ)]

theorem Dual.sums (h : Dual m n p q) :
    3*W m n ≤ 2*(c m n*c p q) := by
  have hd : 0 < d m n := Nat.pos_of_mul_pos_right (show 0<d m n*d p q by rw [h.ed]; decide)
  have he := h.dual_height
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    _ = 3*((m+n)*(m+3*n)) := by rw [mul_assoc,SharpTriangle.height]
    _ ≤ 2*((m+2*n)*(2*m+3*n)) := by
      linarith only [Nat.zero_le (m^2),Nat.zero_le (n^2),Nat.zero_le (m*n)]
    _ = _ := by rw [mul_assoc,mul_assoc,he,c]

theorem Dual.scale (h : Dual m n p q) :
    2*W m n ^ 2 ≤ c m n ^ 2*c p q ^ 2 := by
  have he := Nat.pow_le_pow_left h.sums 2
  linarith only [he,Nat.zero_le (W m n ^ 2)]

private theorem radical_of_coprime (hc : m.Coprime n) :
    radical (m*n) = radical m*radical n := radical_mul (Nat.coprime_iff_isRelPrime.mp hc)

theorem split_sum (hc : m.Coprime n) :
    radical (G m n)=radical n*radical (m+n)*radical (m+2*n) := by
  have he : n.Coprime (m+n) := (Nat.coprime_add_self_left.mpr hc).symm
  have h₁ : n.Coprime (m+2*n) := by
    rw [show m+2*n=m+n+n by omega,Nat.coprime_add_self_right]
    exact he
  have h₂ : (m+n).Coprime (m+2*n) := by
    rw [show m+2*n=n+(m+n) by omega,Nat.coprime_add_self_right]
    exact he.symm
  rw [G,c,radical_of_coprime (h₁.mul_left h₂),radical_of_coprime he]

private theorem extra_three {a : ℕ} (ha : 0 < a) :
    radical (3*a) = if 3 ∣ a then radical a else 3*radical a := by
  split_ifs with h
  · have hd : 3*a ∣ a^2 := by rw [sq]; exact Nat.mul_dvd_mul h dvd_rfl
    have hr := radical_dvd_radical hd (by positivity)
    rw [radical_pow _ (by decide : 2 ≠ 0)] at hr
    exact Nat.dvd_antisymm hr (radical_dvd_radical (dvd_mul_left ..) (by positivity))
  · rw [radical_of_coprime (Nat.prime_three.coprime_iff_not_dvd.mpr h)]
    rw [radical_of_prime (Nat.prime_iff.mp Nat.prime_three)]
    rfl

private theorem scale_three (hp : 0 < p) (hq : 0 < q) (h3 : ¬3 ∣ p) :
    radical (3*q)*radical (3*(p+q))*radical (3*(p+2*q)) =
      3^2*(radical q*radical (p+q)*radical (p+2*q)) := by
  rw [extra_three hq,extra_three (show 0<p+q by omega),extra_three (show 0<p+2*q by omega)]
  have hu : 3 ∣ q ∨ 3 ∣ p+q ∨ 3 ∣ p+2*q := by
    have hh : p%3=1 ∨ p%3=2 := by omega
    have ht : q%3=0 ∨ q%3=1 ∨ q%3=2 := by omega
    rcases hh with hh|hh <;> rcases ht with ht|ht|ht <;> omega
  split_ifs <;> first | omega | ring

private theorem dual_lines (hc : m.Coprime n) (h : Dual m n p q) :
    radical m * radical (m+3*n) * radical (2*m+3*n) = d m n ^ 2 * radical (G p q) := by
  have ep := h.ep
  have eq := h.eq
  rw [split_sum h.cp]
  rw [divisor hc] at ep eq ⊢
  split_ifs at ep eq ⊢ with h3
  · have hn : ¬3 ∣ n := fun h' => Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) h3 h' hc
    rw [show m=3*q by omega,show 3*q+3*n=3*(p+q) by omega,
      show 2*(3*q)+3*n=3*(p+2*q) by omega,scale_three h.hp h.hq (by omega)]
  · rw [show m=q by omega,show q+3*n=p+q by omega,show 2*q+3*n=p+2*q by omega]
    simp

theorem Dual.radicals (h : Dual m n p q) (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    radical (G m n)*radical (G p q)=2*radical (M m n) := by
  have hd : 0 < d m n := by rw [divisor hc]; split <;> decide
  apply Nat.eq_of_mul_eq_mul_left (show 0 < d m n ^ 2 by positivity)
  have he : P m n = radical n * radical m * radical (m+n) * radical (m+2*n) *
      radical (2*m+3*n) * radical (m+3*n) := by
    simp [P,Carrier.L,Carrier.a,Carrier.b,Fin.prod_univ_succ]
    ring
  calc
    _ = radical (G m n)*(d m n ^ 2*radical (G p q)) := by ring
    _ = P m n := by rw [← dual_lines hc h,split_sum hc,he]; ring
    _ = _ := by rw [exact_product hm hn hc]; ring

noncomputable section

open scoped Classical

def Small (t : ℝ) (a b : ℕ) : Prop :=
  (radical (a*b*(a+b)):ℕ) < ((a+b:ℕ):ℝ)^t

theorem Dual.select (h : Dual m n p q) (hm : 0 < m) (hn : 0 < n)
    (hc : m.Coprime n) {t : ℝ} (ht : 9/8 ≤ t) (hbad : Small t (x m n) (y m n)) :
    Small t n (m+n) ∨ Small t q (p+q) := by
  have he : n+(m+n)=c m n := by unfold c; omega
  have he' : q+(p+q)=c p q := by unfold c; omega
  unfold Small
  rw [he,he']
  by_contra! hno
  have hrad : (radical (M m n):ℕ) < (W m n:ℝ)^t := hbad
  have hs : (13:ℝ)*(W m n:ℝ) ≤ 7*((c m n:ℝ)*c p q) := by exact_mod_cast h.sums_lower
  have hc' : (2:ℝ) ≤ (13/7:ℝ)^t := by
    calc
      _ ≤ (13/7:ℝ)^(9/8:ℝ) := by
        apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity)
        rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 13/7)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht
  have ht' : 0 ≤ t := by linarith
  apply lt_irrefl (2*(radical (M m n):ℕ) : ℝ)
  calc
    _ < 2*(W m n:ℝ)^t := mul_lt_mul_of_pos_left hrad (by norm_num)
    _ ≤ (13/7:ℝ)^t*(W m n:ℝ)^t := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = ((13/7:ℝ)*(W m n:ℝ))^t := (Real.mul_rpow (by norm_num) (by positivity)).symm
    _ ≤ ((c m n:ℝ)*c p q)^t := Real.rpow_le_rpow (by positivity) (by linarith only [hs]) ht'
    _ = (c m n:ℝ)^t*(c p q:ℝ)^t := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ (radical (G m n):ℕ) * ((radical (G p q):ℕ):ℝ) :=
      mul_le_mul hno.1 hno.2 (by positivity) (by positivity)
    _ = _ := by exact_mod_cast h.radicals hm hn hc

def sums (t : ℝ) (H : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (H+1)) ×ˢ (Finset.range (H+1))).filter fun z =>
    0 < z.1 ∧ z.1 < z.2 ∧ z.1.Coprime z.2 ∧ z.1+z.2 ≤ H ∧ Small t z.1 z.2

def exceptions (t : ℝ) (X : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (X+1)) ×ˢ (Finset.range (X+1))).filter fun z =>
    0 < z.1 ∧ z.1 ≤ z.2 ∧ z.1.Coprime z.2 ∧ z.1+z.2 ≤ X ∧
    Small t z.1 z.2 ∧ ∃ k, Q z.1 z.2=k^2

def output (z : ℕ × ℕ) : ℕ × ℕ :=
  (min (x (z.2-z.1) z.1) (y (z.2-z.1) z.1),
    max (x (z.2-z.1) z.1) (y (z.2-z.1) z.1))

variable {t : ℝ} {X H : ℕ}

private theorem to_sums (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (hw : W m n ≤ X) (h : Small t n (m+n)) :
    (n,m+n) ∈ sums t (Nat.sqrt (4*X)) := by
  have hh : n+(m+n) ≤ Nat.sqrt (4*X) := by
    rw [show n+(m+n)=c m n by unfold c; omega,Nat.le_sqrt,← sq]
    exact (short hc).trans (Nat.mul_le_mul_left _ hw)
  simp only [sums,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  exact ⟨⟨by omega,by omega⟩,hn,by omega,(Nat.coprime_add_self_left.mpr hc).symm,hh,h⟩

/-- Count each triangle just once. The statement is a finite-set inclusion. -/
theorem subset (ht : 9/8 ≤ t) (X : ℕ) :
    exceptions t X ⊆ (sums t (Nat.sqrt (4*X))).image output := by
  rintro ⟨A,B⟩ h
  simp only [exceptions,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at h
  obtain ⟨_,hA,hAB,hc,hw,hbad,k,he⟩ := h
  obtain ⟨m,n,hm,hn,hmn,rx,ry⟩ := parametrize hA (by omega) hc he
  subst A B
  obtain ⟨p,q,h⟩ := dual hm hn hmn
  rcases h.select hm hn hmn ht hbad with h₁|h₂
  · apply Finset.mem_image.mpr
    exact ⟨_,to_sums hm hn hmn hw h₁,by
      simp only [output,Nat.add_sub_cancel,min_eq_left hAB,max_eq_right hAB]⟩
  · have hh : W p q ≤ X := h.height.trans_le hw
    apply Finset.mem_image.mpr
    exact ⟨_,to_sums h.hp h.hq h.cp hh h₂,by
      simp only [output,Nat.add_sub_cancel,h.swap.1,h.swap.2,min_eq_right hAB,max_eq_left hAB]⟩

theorem count (ht : 9/8 ≤ t) (X : ℕ) :
    (exceptions t X).card ≤ (sums t (Nat.sqrt (4*X))).card :=
  (Finset.card_le_card (subset ht X)).trans Finset.card_image_le

end

end TriangleCount

#print axioms TriangleCount.parametrize
#print axioms TriangleCount.dual
#print axioms TriangleCount.Dual.swap
#print axioms TriangleCount.Dual.height
#print axioms TriangleCount.short
#print axioms TriangleCount.Dual.perimeter
#print axioms TriangleCount.Dual.sums_lower
#print axioms TriangleCount.Dual.sums
#print axioms TriangleCount.Dual.scale
#print axioms TriangleCount.split_sum
#print axioms TriangleCount.Dual.radicals
#print axioms TriangleCount.Dual.select
#print axioms TriangleCount.subset
#print axioms TriangleCount.count
