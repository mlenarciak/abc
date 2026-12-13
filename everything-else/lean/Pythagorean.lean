import Triangle
import TriangleForward
namespace Pythagorean
open UniqueFactorizationMonoid
open Triangle (S T Q)

def Criterion : Prop := ∀ ε : ℝ, 0<ε → ∃ K : ℝ, 0<K ∧ ∀ u v : ℕ,
  0<v → v<u → u.Coprime v → 3∣v → IsSquare u → IsSquare v → IsSquare (u-v) →
  ((S u v+T u v:ℕ):ℝ)^2 ≤ K*((radical (S u v*T u v*(S u v+T u v)):ℕ):ℝ)^(1+ε)

theorem primitive {u v : ℕ} (h : v<u) (hc : u.Coprime v) (hd : 3∣v) :
    (S u v).Coprime (T u v) := by
  let g := (S u v).gcd (T u v)
  have hg : g∣3 := Triangle.gcd_dvd_three u v h.le hc
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hg with h1|h3
  · exact h1
  · have hh : 3∣T u v := h3 ▸ (Nat.gcd_dvd_right (S u v) (T u v))
    have ht : v.Coprime (T u v) := ((Nat.coprime_sub_self_left h.le).mpr hc).symm.mul_right
      ((Nat.coprime_add_self_left).mpr hc).symm
    have := ht.gcd_eq_one
    have := Nat.dvd_gcd hd hh
    omega

theorem of_abc (abc : Iut.ClassicalABC) : Criterion := by
  intro ε he
  obtain ⟨K,hK,ht⟩ := TriangleForward.of_abc abc ε he
  refine ⟨K,hK,fun u v hv h hc hd _ _ _ => ?_⟩
  apply ht
  · unfold S;positivity
  · unfold T;have := Nat.sub_pos_of_lt h;positivity
  · exact primitive h hc hd
  · exact ⟨Q u v, by simpa [TriangleForward.Q,Q,pow_two] using (Triangle.identities u v h.le).1⟩

private theorem parametrization {r s : ℕ} (hr : s<r) (hs : 0<s) (hc : r.Coprime s)
    (hp : r%2 ≠ s%2) :
    ∃ x l k : ℕ, x=r^2+s^2 ∧ l=(r-s)*(r+s) ∧ k=2*r*s ∧
    0<l ∧ 0<k ∧ x.Coprime l ∧ x.Coprime k ∧ x^2=l^2+k^2 ∧ (3∣l ∨ 3∣k) := by
  let x := r^2+s^2
  let l := (r-s)*(r+s)
  let k := 2*r*s
  have hr0 : 0<r := by omega
  have hl : 0<l := by dsimp [l];have := Nat.sub_pos_of_lt hr;positivity
  have hk : 0<k := by dsimp [k];positivity
  have hx2 : x.Coprime 2 := by
    apply Nat.Coprime.symm
    apply (Nat.prime_two.coprime_iff_not_dvd).mpr
    dsimp [x]
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod,Nat.pow_mod s]
    rcases Nat.mod_two_eq_zero_or_one r with h|h <;> rcases Nat.mod_two_eq_zero_or_one s with h'|h' <;> simp_all
  have hxr : x.Coprime r := (Nat.coprime_add_iff_right (dvd_pow_self r (by decide : 2≠0))).2
    (hc.pow_right 2) |>.symm
  have hxs : x.Coprime s := (Nat.coprime_add_iff_left (dvd_pow_self s (by decide : 2≠0))).2
    (hc.symm.pow_right 2) |>.symm
  have hxl : x.Coprime l := by
    have hz : l+x=2*r^2 := by
      obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hr.le
      simp only [x,l,Nat.add_sub_cancel_left];ring
    exact (Nat.coprime_add_self_right).mp (hz ▸ hx2.mul_right (hxr.pow_right 2))
  refine ⟨x,l,k,rfl,rfl,rfl,hl,hk,hxl,(hx2.mul_right hxr).mul_right hxs,?_,?_⟩
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hr.le
    simp only [x,l,k,Nat.add_sub_cancel_left];ring
  · by_cases h : 3∣r
    · exact Or.inr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
    by_cases h' : 3∣s
    · exact Or.inr (dvd_mul_of_dvd_right h' _)
    left
    by_cases ha : r%3=s%3
    · exact dvd_mul_of_dvd_left (show 3∣r-s by omega) _
    · exact dvd_mul_of_dvd_right (show 3∣r+s by omega) _

private theorem radmul (m n : ℕ) : radical (m*n) ≤ radical m*radical n :=
  Nat.le_of_dvd (by positivity) radical_mul_dvd

private theorem estimates {r x l k : ℕ} (hl : 0<l) (hk : 0<k)
    (hx : x^2=l^2+k^2) (hxlo : r^2≤x) (hxhi : x≤2*r^2) :
    let u:=x^2
    let v:=l^2
    v<u ∧ r^8≤S u v+T u v ∧
    radical (S u v*T u v*(S u v+T u v)) ≤ radical (x*l*k)*(12*r^4)^3 := by
  dsimp only
  have hv : l^2<x^2 := by
    have : 0<k^2 := by positivity
    omega
  have hsub : x^2-l^2=k^2 := by omega
  have hsum : S (x^2) (l^2)+T (x^2) (l^2) = (x^2)^2+2*x^2*l^2 := by
    unfold S T
    rw [hsub]
    nlinarith [congrArg (fun w : ℕ => w*(x^2+l^2)) hx]
  have hh : x^2 ≤ 4*r^4 := by
    calc
      x^2 ≤ (2*r^2)^2 := Nat.pow_le_pow_left hxhi _
      _ = _ := by ring
  let E := (x^2+l^2)*(2*x^2+l^2)*(x^2+2*l^2)
  have he : E ≤ (12*r^4)^3 := by
    dsimp [E]
    calc
      _ ≤ (12*r^4)*(12*r^4)*(12*r^4) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ = _ := by ring
  have hp : 0<E := by dsimp [E];positivity
  refine ⟨hv,?_,?_⟩
  · rw [hsum]
    calc r^8 = (r^2)^4 := by ring
         _ ≤ x^4 := Nat.pow_le_pow_left hxlo _
         _ ≤ _ := by nlinarith
  · rw [(Triangle.identities _ _ hv.le).2,hsub]
    calc
      _ = radical ((x*l*k)^2*E) := by congr 1;dsimp [E];ring
      _ ≤ _ := (radmul _ _).trans (by rw [radical_pow _ (by decide : 2≠0)]
                                      exact Nat.mul_le_mul_left _ ((Nat.radical_le_self_iff.mpr hp.ne').trans he))

theorem transfer {r s : ℕ} (hr : s<r) (hs : 0<s) (hc : r.Coprime s) (hp : r%2≠s%2) :
    ∃ u v : ℕ, 0<v ∧ v<u ∧ u.Coprime v ∧ 3∣v ∧ IsSquare u ∧ IsSquare v ∧ IsSquare (u-v) ∧
      r^8≤S u v+T u v ∧
      radical (S u v*T u v*(S u v+T u v)) ≤ 13824*r^15*radical (r*s*(r-s)) := by
  obtain ⟨x,l,k,hx,hl,hk,hl0,hk0,hcl,hck,he,hd⟩ := parametrization hr hs hc hp
  have h1 : r^2≤x := by omega
  have h2 : x≤2*r^2 := by nlinarith [Nat.pow_le_pow_left hr.le 2]
  have hr0 : 0<r := by omega
  have hrad : radical (x*l*k) ≤ (8*r^3)*radical (r*s*(r-s)) := by
    have hpos : 0<2*x*(r+s) := by rw [hx];positivity
    calc
      _ = radical ((2*x*(r+s))*(r*s*(r-s))) := by congr 1;rw [hl,hk];ring
      _ ≤ _ := (radmul _ _).trans (Nat.mul_le_mul_right _ ((Nat.radical_le_self_iff.mpr hpos.ne').trans (by
        calc 2*x*(r+s) ≤ (2*(2*r^2))*(2*r) := Nat.mul_le_mul (by omega) (by omega)
             _ = _ := by ring)))
  have choose {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hci : x.Coprime i) (hdi : 3∣i)
      (hsq : x^2=i^2+j^2) (hrad' : radical (x*i*j) ≤ (8*r^3)*radical (r*s*(r-s))) :
      ∃ u v : ℕ, 0<v ∧ v<u ∧ u.Coprime v ∧ 3∣v ∧ IsSquare u ∧ IsSquare v ∧ IsSquare (u-v) ∧
      r^8≤S u v+T u v ∧
      radical (S u v*T u v*(S u v+T u v)) ≤ 13824*r^15*radical (r*s*(r-s)) := by
    obtain ⟨hv,hlo,hR⟩ := estimates hi hj hsq h1 h2
    refine ⟨x^2,i^2,by positivity,hv,(hci.pow_left 2).pow_right 2,
      dvd_trans hdi (dvd_pow_self i (by decide : 2≠0)), ⟨x,pow_two ..⟩,⟨i,pow_two ..⟩,
      ⟨j,by rw [show x^2-i^2=j^2 by omega,pow_two]⟩,hlo,?_⟩
    exact hR.trans ((Nat.mul_le_mul_right _ hrad').trans_eq (by ring))
  rcases hd with h|h
  · exact choose hl0 hk0 hcl h he hrad
  · exact choose hk0 hl0 hck h (he.trans (Nat.add_comm ..)) (by simpa only [Nat.mul_right_comm x] using hrad)

theorem to_abc (test : Criterion) : Iut.ClassicalABC := by
  intro ε he
  let δ := ε/(16+15*ε)
  have hd : 0<δ := by dsimp [δ];positivity
  have heq : (1+ε)*(1-15*δ)=1+δ := by dsimp [δ];field_simp;ring
  obtain ⟨K,hK,htest⟩ := test δ hd
  let M := K*(13824:ℝ)^(1+δ)
  have hM : 0<M := by dsimp [M];positivity
  let D := M^((1+ε)/(1+δ))
  have chart {c s : ℕ} (h : s<c) (hs : 0<s) (hc : c.Coprime s) (hp : c%2≠s%2) :
      (c:ℝ) ≤ D*((radical (c*s*(c-s)):ℕ):ℝ)^(1+ε) := by
    obtain ⟨u,v,hv,hu,huv,h3,hx,hy,hz,hlo,hr⟩ := transfer h hs hc hp
    let R := radical (c*s*(c-s))
    have hc' : 0<(c:ℝ) := by exact_mod_cast (show 0<c by omega)
    have hR : 0<(R:ℝ) := by exact_mod_cast Nat.radical_pos _
    have ht := htest u v hv hu huv h3 hx hy hz
    have hh : (c:ℝ)^16 ≤ M*((c:ℝ)^15*(R:ℝ))^(1+δ) := calc
      _ ≤ ((S u v+T u v:ℕ):ℝ)^2 := by
        exact_mod_cast (show c^16 ≤ (S u v+T u v)^2 by
          calc c^16 = (c^8)^2 := by ring
               _ ≤ _ := Nat.pow_le_pow_left hlo _)
      _ ≤ _ := ht
      _ ≤ K*(13824*((c:ℝ)^15*(R:ℝ)))^(1+δ) := by
        gcongr
        exact_mod_cast hr.trans_eq (by dsimp [R];ring)
      _ = _ := by dsimp [M];rw [Real.mul_rpow (by norm_num) (by positivity)];ring
    have hl := Real.log_le_log (pow_pos hc' 16) hh
    rw [Real.log_pow,Real.log_mul hM.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
      Real.log_rpow (by positivity),Real.log_mul (pow_pos hc' 15).ne' hR.ne',Real.log_pow] at hl
    change (c:ℝ) ≤ M^((1+ε)/(1+δ))*(R:ℝ)^(1+ε)
    rw [← Real.log_le_log_iff hc' (mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hR _)),
      Real.log_mul (Real.rpow_pos_of_pos hM _).ne' (Real.rpow_pos_of_pos hR _).ne',
      Real.log_rpow hM, Real.log_rpow hR]
    have hscale : 0<(1+ε)/(1+δ) := by positivity
    have hn : (1+ε)/(1+δ)*(1-15*δ)=1 := by field_simp;linarith only [heq]
    have h2 := mul_le_mul_of_nonneg_left hl hscale.le
    have h3 : (1+ε)/(1+δ)*(1+δ)=1+ε := by field_simp
    linear_combination h2 - congrArg (fun w : ℝ => w*Real.log c) hn +
      congrArg (fun w : ℝ => w*Real.log R) h3
  refine ⟨D,fun a b c ha hb hab hc => ?_⟩
  have hac : c.Coprime a := by rw [←hc];simpa using hab.symm
  have hbc : c.Coprime b := by rw [←hc];simpa using hab
  by_cases hp : c%2=a%2
  · have hb' : c%2≠b%2 := by
      intro h'
      have h2a : 2∣a := by omega
      have h2b : 2∣b := by omega
      have hdvd := Nat.dvd_gcd h2a h2b
      rw [hab.gcd_eq_one] at hdvd
      omega
    have hf := chart (by omega : b<c) hb hbc hb'
    rw [show c-b=a by omega, show c*b*a=a*b*c by ring] at hf
    exact hf
  · have hf := chart (by omega : a<c) ha hac hp
    rw [show c-a=b by omega, show c*a*b=a*b*c by ring] at hf
    exact hf

theorem classicalABC_iff : Iut.ClassicalABC ↔ Criterion := ⟨of_abc,to_abc⟩
end Pythagorean
#print axioms Pythagorean.primitive
#print axioms Pythagorean.transfer
#print axioms Pythagorean.classicalABC_iff
