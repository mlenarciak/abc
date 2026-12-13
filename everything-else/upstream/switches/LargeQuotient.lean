import Envelope

/-!
A one-parameter family of consecutive numbers gives unbounded winning
heights as the increment tends to zero.
-/
namespace ABCHeight.Direct
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Real

private theorem consecutive (n : ℕ) :
    ∃ h : ℕ, 0 < h ∧ 1 + 2^(n+1)*h = 3^(2^n) := by
  induction n with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨h,hpos,he⟩ := ih
    refine ⟨h+2^n*h^2,by positivity,?_⟩
    rw [pow_succ 2 n, pow_mul 3, ← he]
    simp only [pow_succ]
    ring

private theorem bound_support (n h : ℕ) (hp : 0 < h) :
    supportSize (1, 2^(n+1)*h, 3^(2^n)) ≤ 6*h := by
  let R := UniqueFactorizationMonoid.radical (M:=ℕ)
  have he : supportSize (1, 2^(n+1)*h, 3^(2^n)) = R (2^(n+1)*h*3^(2^n)) := by
    dsimp [R,supportSize,radical]
    rw [Nat.radical_eq_prod_primeFactors,one_mul]
    rfl
  rw [he]
  have dvd : R (2^(n+1)*h*3^(2^n)) ∣ R (2^(n+1)) * R h * R (3^(2^n)) :=
    dvd_trans UniqueFactorizationMonoid.radical_mul_dvd
      (mul_dvd_mul_right UniqueFactorizationMonoid.radical_mul_dvd _)
  dsimp only [R] at dvd
  rw [UniqueFactorizationMonoid.radical_pow _ (by omega : n + 1 ≠ 0),
    UniqueFactorizationMonoid.radical_pow _ (by positivity : 2^n ≠ (0:ℕ))] at dvd
  have two : R 2 = 2 := by exact UniqueFactorizationMonoid.radical_of_prime (Nat.prime_iff.mp Nat.prime_two)
  have three : R 3 = 3 := by exact UniqueFactorizationMonoid.radical_of_prime (Nat.prime_iff.mp Nat.prime_three)
  change _ ∣ R 2 * R h * R 3 at dvd
  rw [two,three] at dvd
  have hr : 0 < R h := Nat.radical_pos _
  have hb : R h ≤ h := Nat.radical_le_self_iff.mpr hp.ne'
  exact (Nat.le_of_dvd (by positivity) dvd).trans (by omega)

theorem large_quotient (B : ℕ) :
    ∃ v : RawTriple, Admissible v ∧ B * supportSize v < v.2.2 := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (6*B) (by decide : 1 < (2:ℕ))
  obtain ⟨h,hp,he⟩ := consecutive n
  refine ⟨(1,2^(n+1)*h,3^(2^n)),⟨Nat.one_pos,by dsimp; positivity,he,Nat.coprime_one_left _⟩,?_⟩
  have hlt : 6*B < 2^(n+1) := hn.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact lt_of_le_of_lt (Nat.mul_le_mul_left B (bound_support n h hp))
    (show B*(6*h) < 3^(2^n) by
      rw [← he,show B*(6*h)=6*B*h by ring]
      exact (Nat.mul_lt_mul_of_pos_right hlt hp).trans_le (by omega))

theorem beats_height {ε : ℝ} (he : 0 < ε) (B : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∃ v, Admissible v ∧ (B:ℝ) < ratio δ v := by
  obtain ⟨v,hv,hB⟩ := large_quotient B
  have sp : (0:ℝ) < supportSize v := by exact_mod_cast support_pos v
  have cont : Continuous (fun t : ℝ => ratio t v) := by
    change Continuous (fun t : ℝ => (v.2.2:ℝ)/(supportSize v:ℝ)^(1+t))
    exact continuous_const.div (continuous_const.rpow (continuous_const.add continuous_id)
      fun _ => Or.inl sp.ne') (fun _ => by positivity)
  have h₀ : (B:ℝ) < ratio 0 v := by
    change (B:ℝ) < (v.2.2:ℝ)/(supportSize v:ℝ)^(1+(0:ℝ))
    rw [add_zero,Real.rpow_one,lt_div_iff₀ sp]
    exact_mod_cast hB
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), (B:ℝ) < ratio t v :=
    (cont.continuousWithinAt.tendsto.eventually (lt_mem_nhds h₀))
  have hl : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t < ε :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds he)
  have hf : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hp,ht,ht'⟩ :=
    (hf.and (hl.and hev)).exists
  exact ⟨t,hp,ht,v,hv,ht'⟩

lemma ratio_le_height {t : RawTriple} {δ : ℝ} (hd : 0 ≤ δ) : ratio δ t ≤ t.2.2 := by
  change (t.2.2:ℝ)/(supportSize t:ℝ)^(1+δ) ≤ _
  exact div_le_self (by positivity)
    (Real.one_le_rpow (by exact_mod_cast support_pos t) (by linarith))

#print axioms large_quotient
#print axioms beats_height

end ABCHeight.Direct
