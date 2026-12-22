import PowerCoordinates
import PowerForward

/-!
# Pointwise comparison for powers of the Eisenstein norm

For U^2 + U*V + V^2 = k^n compare the ratio
  (U+V)^3 / (k * rad(U*V*(U+V)))
to c / rad(abc). The forward constant is 4 for every n ≥ 2. In the
reverse direction the constant is 2*n and U+V ≤ 2*c^(2*n).
-/

namespace EisensteinPower

open TriangleForward (Q G Z)
open UniqueFactorizationMonoid

variable {a b c k m n u v : ℕ}

theorem basic (x y : ℕ) : 3*(x+y)^2 ≤ 4*Q x y ∧ Q x y ≤ (x+y)^2 := by
  unfold Q
  constructor
  · have hh : 2*x*y ≤ x^2 + y^2 := by
      zify
      nlinarith [sq_nonneg ((x:ℤ)-y)]
    linarith only [hh]
  · nlinarith

/-- Preprocessing without parity cases or excluded inputs.
In particular it also works for a=b=1. -/
theorem seed (ha : 0 < a) (hb : 0 < b) (cop : a.Coprime b) (e : a+b=c) :
    ∃ u v, 0 < u ∧ 0 < v ∧ u.Coprime v ∧ 3 ∣ G u v ∧ u+v=c^2 ∧
      radical (G u v) ≤ (a+c) * radical (a*b*c) ∧ G u v = a^2*b*(a+c)*c^2 := by
  have hc : 0 < c := by omega
  let u := a^2
  let v := b*(a+c)
  have he : u+v=c^2 := by unfold u v; rw [← e]; ring
  have hp : a.Coprime c := by rw [← e,Nat.coprime_self_add_right]; exact cop
  have hc' : u.Coprime v :=
    (cop.mul_right (Nat.coprime_self_add_right.mpr hp)).pow_left _
  have h3 : 3 ∣ G u v := by
    have aux : ∀ i j : ZMod 3, i^2 * (j*(i+(i+j))) * (i+j)^2 = 0 := by decide
    unfold G
    rw [he]
    apply (ZMod.natCast_eq_zero_iff ..).mp
    unfold u v
    rw [← e]
    push_cast
    apply aux
  refine ⟨u,v,by unfold u; positivity,by unfold v; positivity,hc',h3,he,?_,by unfold G; rw [he]; unfold u v; ring⟩
  have hd : G u v ∣ (a+c)*(a*b*c)^2 := by
    refine ⟨b,?_⟩
    unfold G
    rw [he]
    unfold u v
    ring
  calc
    _ ≤ radical ((a+c)*(a*b*c)^2) := radmono hd (by positivity)
    _ ≤ radical (a+c) * radical ((a*b*c)^2) := radmul _ _
    _ ≤ _ := by
      rw [radical_pow _ (by decide : 2 ≠ 0)]
      exact Nat.mul_le_mul_right _ (Nat.radical_le_self_iff.mpr (by positivity))

private theorem scale (h : a ≤ b) (e : a+b=c) (hs : u+v=c^2) :
    (c*(a+c))^2 ≤ 4 * Q u v := by
  have h1 : 2*(a+c) ≤ 3*c := by omega
  have h2 := Nat.mul_le_mul_left c h1
  have h3 := Nat.pow_le_pow_left h2 2
  have h4 := (basic u v).1
  rw [hs] at h4
  linarith only [h3,h4,Nat.zero_le (c^4)]

private theorem height (hs : u+v=c^2) {x y : ℕ} (he : Q x y = Q u v ^ n) :
    x+y ≤ 2*c^(2*n) := by
  have h := (basic x y).1
  have h' := Nat.pow_le_pow_left (basic u v).2 n
  rw [hs] at h'
  rw [he] at h
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  have h'' : ((c^2)^2)^n = (c^(2*n))^2 := by
    rw [← pow_mul,← pow_mul,← pow_mul]; ring
  rw [h''] at h'
  linarith only [h,h',Nat.zero_le ((x+y)^2)]

private theorem weighted {p : Pair} {s W : ℕ}
    (hq : q p = (k:ℤ)) (hg : g p ≠ 0) (hn : 0 < n)
    (hs : s^2 ≤ 4*k) (hW : k^n ≤ W^2) :
    s * k * (lucas p n).natAbs ≤ 2 * n * W^3 := by
  let B := Real.sqrt ((k:ℝ)^3)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hb : B^2 = (k:ℝ)^3 := Real.sq_sqrt (by positivity)
  have h₂ : (s:ℝ)*k ≤ 2*B := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,hb]
    have h : (s:ℝ)^2 ≤ 4*k := by exact_mod_cast hs
    calc
      _ ≤ (4*(k:ℝ)) * (k:ℝ)^2 := by gcongr
      _ = _ := by ring
  have hw : B^n ≤ (W:ℝ)^3 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have h : (k:ℝ)^n ≤ (W:ℝ)^2 := by exact_mod_cast hW
    calc
      _ = ((k:ℝ)^n)^3 := by
        rw [← pow_mul,Nat.mul_comm n 2,pow_mul,hb,← pow_mul,Nat.mul_comm 3 n,pow_mul]
      _ ≤ ((W:ℝ)^2)^3 := by gcongr
      _ = _ := by ring
  have h := lucas_bound hq hg hB hb hn
  have he : (s:ℝ) * k * (lucas p n).natAbs ≤ 2 * n * (W:ℝ)^3 := calc
    _ ≤ 2 * B * (lucas p n).natAbs := by gcongr
    _ = 2 * ((lucas p n).natAbs * B) := by ring
    _ ≤ 2 * (n * B^n) := by gcongr
    _ ≤ 2 * (n * (W:ℝ)^3) := by gcongr
    _ = _ := by ring
  exact_mod_cast he

private theorem ordered (ha : 0 < a) (hab : a ≤ b) (cop : a.Coprime b)
    (e : a+b=c) :
    ∃ k, 1 < k ∧ 3*c^4 ≤ 4*k ∧ k ≤ c^4 ∧
      ∀ n : ℕ, 0 < n → ∃ x y, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ Q x y = k^n ∧
      c * k * radical (G x y) ≤ 2*n*(x+y)^3 * radical (a*b*c) ∧
      c^n ≤ x+y ∧ x+y ≤ 2*c^(2*n) := by
  have hb := lt_of_lt_of_le ha hab
  obtain ⟨u,v,hu,hv,hc,h3,hs,hr,_⟩ := seed ha hb cop e
  let k := Q u v
  let p : Pair := (u,v)
  have hq : q p = (k:ℤ) := by simp [k,p,q,Q]
  have hg : (g p).natAbs = G u v := by
    have he : g p = (G u v:ℤ) := by simp [p,g,G]
    rw [he,Int.natAbs_natCast]
  have ht := TriangleForward.coprime hc
  have hck : k.Coprime 3 := Nat.Coprime.of_dvd_right h3 ht
  have hcg : k.Coprime (g p).natAbs := hg.symm ▸ ht
  have hk : 1 < k := by
    have h1 : 0 < u^2 := by positivity
    have h2 : 0 < v^2 := by positivity
    unfold k Q
    omega
  have interval := basic u v
  rw [hs, ← pow_mul] at interval
  refine ⟨k,hk,interval.1,interval.2,fun n hn => ?_⟩
  obtain ⟨x,y,hx,hy,hxy,he,hG⟩ := positive_power hq hk hck hcg hn
  rw [hg] at hG
  have hlo : c^n ≤ x+y := by
    have hc : c^2 ≤ k := by
      rw [← hs]
      unfold k Q
      have hu' : u ≤ u^2 := Nat.le_self_pow (by decide) u
      have hv' : v ≤ v^2 := Nat.le_self_pow (by decide) v
      omega
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul,Nat.mul_comm n 2,pow_mul]
    exact (Nat.pow_le_pow_left hc _).trans (he ▸ (basic x y).2)
  refine ⟨x,y,hx,hy,hxy,he,?_,hlo,height hs he⟩
  have hp : g p ≠ 0 := Int.natAbs_ne_zero.mp (by rw [hg]; unfold G; positivity)
  have hw : k^n ≤ (x+y)^2 := by rw [← he]; exact (basic _ _).2
  have h := weighted hq hp hn (scale hab e hs) hw
  have hl : (lucas p n).natAbs ≠ 0 := by
    intro hz
    have hpos : 0 < G x y := by unfold G; positivity
    rw [hG,hz,mul_zero] at hpos
    omega
  calc
    _ ≤ c * k * (radical (G u v) * radical (lucas p n).natAbs) := by
      rw [hG]; exact Nat.mul_le_mul_left _ (radmul _ _)
    _ ≤ c * k * ((a+c)*radical (a*b*c) * (lucas p n).natAbs) := by
      gcongr
      exact Nat.radical_le_self_iff.mpr hl
    _ = c*(a+c)*k*(lucas p n).natAbs * radical (a*b*c) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

/-- Uniform in the input, with no excluded slopes. -/
theorem simultaneous (ha : 0 < a) (hb : 0 < b) (cop : a.Coprime b)
    (e : a+b=c) :
    ∃ k, 1 < k ∧ 3*c^4 ≤ 4*k ∧ k ≤ c^4 ∧
      ∀ n : ℕ, 0 < n → ∃ x y, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ Q x y = k^n ∧
      c * k * radical (G x y) ≤ 2*n*(x+y)^3 * radical (a*b*c) ∧
      c^n ≤ x+y ∧ x+y ≤ 2*c^(2*n) := by
  rcases le_total a b with h|h
  · exact ordered ha h cop e
  · simpa only [Nat.mul_comm b a] using ordered hb h cop.symm ((Nat.add_comm ..).trans e)

theorem reverse (ha : 0 < a) (hb : 0 < b) (cop : a.Coprime b)
    (e : a+b=c) (hn : 0 < n) :
    ∃ x y k, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ Q x y = k^n ∧
      c * k * radical (G x y) ≤ 2*n*(x+y)^3 * radical (a*b*c) ∧
      x+y ≤ 2*c^(2*n) := by
  obtain ⟨k,_,_,_,ht⟩ := simultaneous ha hb cop e
  obtain ⟨x,y,hx,hy,hc,he,h,_,hhi⟩ := ht n hn
  exact ⟨x,y,k,hx,hy,hc,he,h,hhi⟩

end EisensteinPower

#print axioms EisensteinPower.basic
#print axioms EisensteinPower.seed
#print axioms EisensteinPower.simultaneous
#print axioms EisensteinPower.reverse
