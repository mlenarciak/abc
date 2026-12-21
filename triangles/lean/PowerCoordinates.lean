import TriangleForward

/-!
# Powers of the Eisenstein norm

All arithmetic is in pairs of integers. In the basis 1, -ω, the
coordinates (x,y) represent x - ωy where ω^2 + ω + 1 = 0.
The product x*y*(x+y) along powers satisfies a Lucas recurrence.
This simultaneously proves divisibility, nonvanishing and primitivity.
-/

namespace EisensteinPower

abbrev Pair := ℤ × ℤ

def q (a : Pair) : ℤ := a.1^2 + a.1*a.2 + a.2^2
def g (a : Pair) : ℤ := a.1 * a.2 * (a.1 + a.2)
def j (a : Pair) : ℤ := (a.1 - a.2) * (2*a.1+a.2) * (a.1+2*a.2)

def step (a b : Pair) : Pair :=
  (a.1*b.1 - a.2*b.2, a.2*b.1 + (a.1+a.2)*b.2)

def coord (a : Pair) : ℕ → Pair
  | 0 => (1,0)
  | n+1 => step a (coord a n)

theorem norm_step (a b : Pair) : q (step a b) = q a * q b := by
  simp only [q,step]
  ring

theorem norm_power (a : Pair) (n : ℕ) : q (coord a n) = (q a)^n := by
  induction n with
  | zero => norm_num [q,coord]
  | succ n ih => rw [coord,norm_step,ih,pow_succ']

theorem discriminant (a : Pair) : j a ^ 2 + 27 * g a ^ 2 = 4 * q a ^ 3 := by
  unfold j g q
  ring

theorem cubic_step (a b : Pair) :
    2 * g (step a b) = j a * g b + g a * j b := by
  simp only [g,j,step]
  ring

theorem trace_step (a b : Pair) :
    2 * j (step a b) = j a * j b - 27 * g a * g b := by
  simp only [g,j,step]
  ring

theorem recurrence (a : Pair) (n : ℕ) :
    g (coord a (n+2)) = j a * g (coord a (n+1)) - q a ^ 3 * g (coord a n) := by
  rw [coord]
  have he := cubic_step a (step a (coord a n))
  have hg := cubic_step a (coord a n)
  have hj := trace_step a (coord a n)
  rw [coord]
  apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
  linear_combination 2 * he - j a * hg + g a * hj - g (coord a n) * discriminant a

def lucas (a : Pair) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => j a * lucas a (n+1) - q a ^ 3 * lucas a n

theorem product_power (a : Pair) (n : ℕ) :
    g (coord a n) = g a * lucas a n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [coord,lucas,g]
  | one => simp [coord,lucas,g,step]
  | more n h₀ h₁ => rw [recurrence,h₀,h₁,lucas]; ring

/-- An elementary way to rule out all exceptional source slopes. -/
theorem lucas_mod (a : Pair) (n : ℕ) :
    lucas a (n+1) ≡ j a ^ n [ZMOD q a] := by
  induction n with
  | zero => simp [lucas]
  | succ n ih =>
    rw [lucas,pow_succ' (j a) n]
    have h : q a ^ 3 * lucas a n ≡ 0 [ZMOD q a] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0)) _)
    simpa only [sub_zero] using (ih.mul_left (j a)).sub h

variable {a : Pair} {k n : ℕ}

theorem coprime_trace (hq : q a = (k:ℤ)) (ht : k.Coprime 3)
    (hg : k.Coprime (g a).natAbs) : k.Coprime (j a).natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp hpk hpj
  have he := discriminant a
  rw [hq] at he
  have hk : (p:ℤ) ∣ 4 * (k:ℤ)^3 :=
    dvd_mul_of_dvd_right (dvd_pow ((Int.natCast_dvd_natCast).mpr hpk) (by decide : 3 ≠ 0)) _
  have hh : (p:ℤ) ∣ 27 * g a ^ 2 := by
    rw [← he] at hk
    exact (dvd_add_right (dvd_pow (Int.natCast_dvd.mpr hpj) (by decide : 2 ≠ 0))).mp hk
  have h : p ∣ 3^3 * (g a).natAbs^2 := by
    rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_pow] at hh
    exact hh
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpk h ((ht.pow_right 3).mul_right (hg.pow_right 2))

theorem coprime_power (hq : q a = (k:ℤ)) (ht : k.Coprime 3)
    (hg : k.Coprime (g a).natAbs) (hn : 0 < n) :
    k.Coprime (g (coord a n)).natAbs := by
  rw [product_power,Int.natAbs_mul]
  apply hg.mul_right
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply Nat.coprime_of_dvd
  intro p hp hpk hx
  have h : (p:ℤ) ∣ q a := hq ▸ (Int.natCast_dvd_natCast.mpr hpk)
  have he := ((lucas_mod a m).of_dvd h).dvd_iff.mp (Int.natCast_dvd.mpr hx)
  rw [Int.natCast_dvd,Int.natAbs_pow] at he
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpk he ((coprime_trace hq ht hg).pow_right m)

/-- The three coordinates never vanish. -/
theorem nonzero (hq : q a = (k:ℤ)) (hk : 1 < k) (ht : k.Coprime 3)
    (hg : k.Coprime (g a).natAbs) (hn : 0 < n) : g (coord a n) ≠ 0 := by
  intro hz
  have hc := coprime_power hq ht hg hn
  rw [hz,Int.natAbs_zero,Nat.coprime_zero_right] at hc
  omega

variable {B : ℝ}

private theorem trace_bound (hq : q a = (k:ℤ)) (hB : 0 ≤ B)
    (hb : B^2 = (k:ℝ)^3) (n : ℕ) : |(j (coord a n) : ℝ)| ≤ 2 * B^n := by
  have he := discriminant (coord a n)
  rw [norm_power,hq] at he
  have h : (j (coord a n) : ℝ)^2 + 27*(g (coord a n):ℝ)^2 = 4*((k:ℝ)^n)^3 :=
    by exact_mod_cast he
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,← pow_mul,Nat.mul_comm n 2,pow_mul,hb,← pow_mul,
    Nat.mul_comm 3 n,pow_mul]
  nlinarith only [h, sq_nonneg (g (coord a n):ℝ)]

private theorem growth (hq : q a = (k:ℤ)) (hB : 0 ≤ B)
    (hb : B^2 = (k:ℝ)^3) (n : ℕ) :
    |(g (coord a (n+1)) : ℝ)| ≤ ((n:ℝ)+1) * B^n * |(g a:ℝ)| := by
  have hj : |(j a:ℝ)| ≤ 2*B := by
    simpa [j,coord,step] using trace_bound hq hB hb 1
  induction n with
  | zero => simp [coord,step,g]
  | succ n ih =>
    have he := cubic_step a (coord a (n+1))
    have hr : 2*(g (coord a (n+2)) : ℝ) =
        (j a:ℝ) * g (coord a (n+1)) + (g a:ℝ) * j (coord a (n+1)) := by
      rw [coord]
      exact_mod_cast he
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    calc
      _ = |2*(g (coord a (n+2)) : ℝ)| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      _ ≤ |(j a:ℝ)| * |(g (coord a (n+1)) : ℝ)| +
          |(g a:ℝ)| * |(j (coord a (n+1)):ℝ)| := by
            rw [hr, ← abs_mul, ← abs_mul]
            exact abs_add_le _ _
      _ ≤ (2*B) * (((n:ℝ)+1)*B^n*|(g a:ℝ)|) + |(g a:ℝ)| * (2*B^(n+1)) := by
            gcongr
            exact trace_bound hq hB hb _
      _ = _ := by push_cast; ring

theorem lucas_bound (hq : q a = (k:ℤ)) (ha : g a ≠ 0) (hB : 0 ≤ B)
    (hb : B^2 = (k:ℝ)^3) (hn : 0 < n) :
    ((lucas a n).natAbs : ℝ) * B ≤ n * B^n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hg := growth hq hB hb m
  rw [product_power,Int.cast_mul,abs_mul,mul_comm _ |(g a:ℝ)|] at hg
  have hp : 0 < |(g a:ℝ)| := abs_pos.mpr (by exact_mod_cast ha)
  have he := le_of_mul_le_mul_left hg hp
  have e : ((lucas a m.succ).natAbs:ℝ) = |(lucas a m.succ:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [e,Nat.cast_succ,pow_succ,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he hB

open TriangleForward (Q G)

private theorem sort_signed {x y : ℤ} (h : g (x,y) ≠ 0) :
    ∃ r s : ℤ, 0 < r ∧ 0 < s ∧ q (r,s) = q (x,y) ∧
      (g (r,s) = g (x,y) ∨ g (r,s) = -g (x,y)) := by
  have hx : x ≠ 0 := by intro e; apply h; simp [g,e]
  have hy : y ≠ 0 := by intro e; apply h; simp [g,e]
  have hz : x+y ≠ 0 := by intro e; apply h; simp [g,e]
  rcases hx.lt_or_gt with hx|hx <;> rcases hy.lt_or_gt with hy|hy
  · exact ⟨-x,-y,by omega,by omega,by simp [q],Or.inr (by simp only [g]; ring)⟩
  · rcases hz.lt_or_gt with h|h
    · exact ⟨y,-(x+y),by omega,by omega,by simp only [q]; ring,Or.inl (by simp only [g]; ring)⟩
    · exact ⟨-x,x+y,by omega,by omega,by simp only [q]; ring,Or.inr (by simp only [g]; ring)⟩
  · rcases hz.lt_or_gt with h|h
    · exact ⟨x,-(x+y),by omega,by omega,by simp only [q]; ring,Or.inl (by simp only [g]; ring)⟩
    · exact ⟨-y,x+y,by omega,by omega,by simp only [q]; ring,Or.inr (by simp only [g]; ring)⟩
  · exact ⟨x,y,hx,hy,rfl,Or.inl rfl⟩

private theorem sort_positive {b : Pair} (h : g b ≠ 0) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ (Q u v:ℤ) = q b ∧ G u v = (g b).natAbs := by
  obtain ⟨x,y,hx,hy,hq,hg⟩ := sort_signed (x := b.1) (y := b.2) h
  lift x to ℕ using hx.le
  lift y to ℕ using hy.le
  refine ⟨x,y,by exact_mod_cast hx,by exact_mod_cast hy,?_,?_⟩
  · rw [← hq]
    simp [q,Q]
  · have he : (G x y:ℤ) = g (x,y) := by simp [G,g]
    rw [← Int.natAbs_natCast (G x y), he]
    rcases hg with he|he <;> simp [he]

private theorem primitive {x y : ℕ} (h : (Q x y).Coprime (G x y)) : x.Coprime y := by
  apply Nat.coprime_of_dvd
  intro p hp hx hy
  have hq : p ∣ Q x y := dvd_add
    (dvd_add (dvd_pow hx (by decide : 2≠0)) (dvd_mul_of_dvd_left hx y))
    (dvd_pow hy (by decide : 2≠0))
  have hg : p ∣ G x y := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx y) _
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hq hg h

/-- Sorting a power gives a primitive positive pair of the required norm.
The last identity is an equality of integers in absolute value. -/
theorem positive_power (hq : q a = (k:ℤ)) (hk : 1 < k) (ht : k.Coprime 3)
    (hg : k.Coprime (g a).natAbs) (hn : 0 < n) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧ Q u v = k^n ∧
      G u v = (g a).natAbs * (lucas a n).natAbs := by
  obtain ⟨u,v,hu,hv,he,h⟩ := sort_positive (nonzero hq hk ht hg hn)
  rw [norm_power,hq] at he
  have he' : Q u v = k^n := by exact_mod_cast he
  have hc : u.Coprime v := by
    apply primitive
    rw [he',h]
    exact (coprime_power hq ht hg hn).pow_left _
  rw [product_power,Int.natAbs_mul] at h
  exact ⟨u,v,hu,hv,hc,he',h⟩

end EisensteinPower

#print axioms EisensteinPower.norm_power
#print axioms EisensteinPower.discriminant
#print axioms EisensteinPower.recurrence
#print axioms EisensteinPower.product_power
#print axioms EisensteinPower.lucas_mod
#print axioms EisensteinPower.coprime_power
#print axioms EisensteinPower.nonzero
#print axioms EisensteinPower.lucas_bound
#print axioms EisensteinPower.positive_power
