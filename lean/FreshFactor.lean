import Mathlib

namespace FreshFactor

def fresh (B C : ℕ) := C / B^2

theorem extract {B C : ℕ} (hB : 0 < B) (hC : 0 < C)
    (h : ∀ p : ℕ, p.Prime → p ∣ B → C.factorization p = 2*B.factorization p) :
    0 < fresh B C ∧ C = B^2 * fresh B C ∧ B.Coprime (fresh B C) := by
  have hd : B^2 ∣ C := by
    apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hB.ne') hC.ne').mp
    intro p
    rw [Nat.factorization_pow]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p.Prime
    · by_cases hb : p ∣ B
      · exact (h p hp hb).ge
      · simp [Nat.factorization_eq_zero_of_not_dvd hb]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have he : C = B^2*fresh B C := (Nat.mul_div_cancel' hd).symm
  have hf : fresh B C ≠ 0 := by intro hf; simp [hf] at he; omega
  refine ⟨Nat.pos_of_ne_zero hf, he, ?_⟩
  apply Nat.coprime_of_dvd
  intro p hp hb hf'
  have eq := h p hp hb
  conv_lhs at eq => rw [he, Nat.factorization_mul (pow_ne_zero _ hB.ne') hf,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have pos := hp.factorization_pos_of_dvd hf hf'
  omega

theorem square_decomposition (n : ℕ) : ∃ d z : ℕ, z^2 * d = n ∧ Squarefree d := by
  by_cases hn : n = 0
  · exact ⟨1, 0, by simp [hn], squarefree_one⟩
  obtain ⟨d, z, _, _, h, hs⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hn)
  exact ⟨d, z, h, hs⟩

/-- The arithmetic squarefree kernel, used only at positive inputs. -/
noncomputable def sf (n : ℕ) : ℕ := Classical.choose (square_decomposition n)

theorem repr (n : ℕ) : ∃ z, z^2 * sf n = n ∧ Squarefree (sf n) :=
  Classical.choose_spec (square_decomposition n)

theorem kernel_of_repr {n d z : ℕ} (hn : 0 < n) (hs : Squarefree d) (he : z^2*d=n) :
    sf n = d := by
  obtain ⟨w, hw, hsf⟩ := repr n
  have hz : z ≠ 0 := by intro hh; simp [hh] at he; omega
  have hdz : d ≠ 0 := by intro hh; simp [hh] at he; omega
  have hwz : w ≠ 0 := by intro hh; simp [hh] at hw; omega
  have hsz : sf n ≠ 0 := by intro hh; simp [hh] at hw; omega
  apply Nat.factorization_inj hsz hdz
  ext p
  have eq := congrArg (fun m : ℕ => m.factorization p) (hw.trans he.symm)
  simp only [Nat.factorization_mul (pow_ne_zero _ hwz) hsz,
    Nat.factorization_mul (pow_ne_zero _ hz) hdz, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at eq
  have h1 := hsf.natFactorization_le_one p
  have h2 := hs.natFactorization_le_one p
  omega

theorem kernel_and_square_part {B C : ℕ} (hB : 0 < B) (hC : 0 < C)
    (h : ∀ p : ℕ, p.Prime → p ∣ B → C.factorization p = 2*B.factorization p) :
    sf C = sf (fresh B C) ∧ ∃ z > 0, fresh B C = sf C*z^2 ∧ C = sf C*(B*z)^2 := by
  obtain ⟨hf,he,_⟩ := extract hB hC h
  obtain ⟨z,hz,hs⟩ := repr (fresh B C)
  have he' : (B*z)^2*sf (fresh B C) = C := by apply Eq.trans _ he.symm; linear_combination B^2*hz
  have hk := kernel_of_repr hC hs he'
  refine ⟨hk,z,?_,?_,?_⟩
  · by_contra! h0
    have := Nat.eq_zero_of_le_zero h0
    simp [this] at hz
    omega
  · rw [hk, mul_comm, hz]
  · rw [hk, mul_comm, he']

end FreshFactor

#print axioms FreshFactor.extract
#print axioms FreshFactor.kernel_of_repr
#print axioms FreshFactor.kernel_and_square_part
