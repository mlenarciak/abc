import Mathlib.Tactic

/-! The alternating powers in a palindromic continued-fraction word give powers
of one fixed two by two matrix. All definitions use the actual digit products. -/
namespace PellAppellWords

variable {R : Type*} [CommRing R]
abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

def digit (a : R) : Mat R := !![a, 1; 1, 0]
def pair (a f : R) (j e : ℕ) : Mat R := digit (a*f^j) * digit (a*f^e)
def wordPrefix (a f : R) (k : ℕ) : ℕ → Mat R
  | 0 => 1
  | j+1 => wordPrefix a f k j * pair a f j (k-(j+1))
def scale (f : R) (j : ℕ) : Mat R := !![f^j, 0; 0, 1]
def core (a f : R) (k : ℕ) : Mat R := !![f+a^2*f^k, a; a*f^k, 1]
def trCore (a f : R) (k : ℕ) : R := 1+f+a^2*f^k
def cont (a f : R) (k j : ℕ) : R := wordPrefix a f k j 0 0

private theorem pair_scale (a f : R) (j e : ℕ) :
    pair a f j e * scale f (j+1) = scale f j * core a f (j+1+e) := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp [pair, digit, scale, core, pow_add] <;> ring

/-- The diagonal intertwining identity for each prefix, including the full word. -/
theorem word_power (a f : R) (k j : ℕ) (hj : j ≤ k) :
    wordPrefix a f k j * scale f j = core a f k ^ j := by
  induction j with
  | zero =>
    ext i l
    fin_cases i <;> fin_cases l <;> simp [wordPrefix, scale]
  | succ j ih =>
    have he : j+1+(k-(j+1)) = k := by omega
    calc
      wordPrefix a f k (j+1) * scale f (j+1) =
          wordPrefix a f k j * (pair a f j (k-(j+1)) * scale f (j+1)) := mul_assoc ..
      _ = wordPrefix a f k j * (scale f j * core a f k) := by rw [pair_scale, he]
      _ = core a f k ^ (j+1) := by rw [← mul_assoc, ih (by omega), pow_succ]

/-- Clearing the center equation before imposing any relation between the
initial digit and the common base. -/
theorem cleared_center (a f : R) (k : ℕ) :
    let S := wordPrefix a f k k
    a*S 1 1 + (a^2*f^k+f-1)*S 0 1 = a*f^k*S 0 0 := by
  have h : (wordPrefix a f k k * scale f k) * core a f k =
      core a f k * (wordPrefix a f k k * scale f k) := by
    rw [word_power a f k k (le_refl k), ← pow_succ, ← pow_succ']
  have he := congrArg (fun M : Mat R => M 0 1) h
  simp [scale, core, Matrix.mul_apply, Fin.sum_univ_two] at he
  dsimp only
  linear_combination -he

private theorem top (a f : R) (k j : ℕ) (hj : j ≤ k) :
    f^j * cont a f k j = (core a f k ^ j) 0 0 := by
  rw [← word_power a f k j hj]
  simp [scale, cont, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem right (a f : R) (k j : ℕ) (hj : j ≤ k) :
    wordPrefix a f k j 0 1 = (core a f k ^ j) 0 1 := by
  rw [← word_power a f k j hj]
  simp [scale, Matrix.mul_apply, Fin.sum_univ_two]

private theorem core_recurrence (a f : R) (k j : ℕ) :
    (core a f k ^ (j+2)) 0 0 =
    trCore a f k * (core a f k ^ (j+1)) 0 0 - f * (core a f k ^ j) 0 0 := by
  rw [pow_succ (core a f k) (j+1), pow_succ (core a f k) j]
  simp [Matrix.mul_apply, Fin.sum_univ_two, core, trCore]
  ring

section Domain
variable [IsDomain R]

/-- Two consecutive even prefixes determine the preceding continuant. -/
theorem prefix_recurrence (a f : R) (hf : f ≠ 0) (k j : ℕ) (hj : j+2 ≤ k) :
    cont a f k j = trCore a f k * cont a f k (j+1) - f * cont a f k (j+2) := by
  have h := core_recurrence a f k j
  rw [← top a f k (j+2) hj, ← top a f k (j+1) (by omega), ← top a f k j (by omega)] at h
  apply mul_left_cancel₀ (pow_ne_zero (j+1) hf)
  simp only [pow_succ] at h ⊢
  linear_combination h

/-- The penultimate wordPrefix is exactly P−AD. -/
theorem penultimate (a f : R) (hf : f ≠ 0) (m : ℕ) :
    cont a f (m+1) (m+1) - a * wordPrefix a f (m+1) (m+1) 0 1 = cont a f (m+1) m := by
  let N := core a f (m+1)
  have h : (N^(m+1)) 0 0 - a*f^(m+1)*(N^(m+1)) 0 1 = f*(N^m) 0 0 := by
    rw [pow_succ]; simp [N, core, Matrix.mul_apply, Fin.sum_univ_two]; ring
  dsimp only [N] at h
  rw [← top a f (m+1) (m+1) (by omega), ← right a f (m+1) (m+1) (by omega),
      ← top a f (m+1) m (by omega)] at h
  apply mul_left_cancel₀ (pow_ne_zero (m+1) hf)
  simp only [pow_succ] at h ⊢
  linear_combination h

end Domain

/-- The coefficients of (1+aλ)^j in the basis (1,λ), where λ²=sλ+h. -/
def coefficients (a s h : R) : ℕ → R × R
  | 0 => (1, 0)
  | j+1 =>
    let (c,d) := coefficients a s h j
    (c+a*h*d, a*c+(1+a*s)*d)

def regular (c d s h : R) : Mat R := !![c+s*d, d; h*d, c]

/-- The power in the genuine digit word has these explicit quadratic coefficients. -/
theorem core_power (a f s : R) (k j : ℕ) (hs : 1+a*s = f+a^2*f^k) :
    core a f k ^ j = regular (coefficients a s (f^k) j).1
                            (coefficients a s (f^k) j).2 s (f^k) := by
  induction j with
  | zero =>
    ext i l
    fin_cases i <;> fin_cases l <;> simp [regular, coefficients]
  | succ j ih =>
    rw [pow_succ, ih]
    ext i l
    fin_cases i <;> fin_cases l <;> simp [regular, core, coefficients, ← hs] <;> ring

/-- The two coordinates of the quadratic power (1+aλ)^k read off the Gram word. -/
theorem word_coefficients (a f s : R) (k : ℕ) (hs : 1+a*s = f+a^2*f^k) :
    let c := (coefficients a s (f^k) k).1
    let d := (coefficients a s (f^k) k).2
    wordPrefix a f k k 0 1 = d ∧ wordPrefix a f k k 1 1 = c ∧ f^k*cont a f k k = c+s*d := by
  have h := word_power a f k k (le_refl k)
  rw [core_power a f s k k hs] at h
  refine ⟨?_, ?_, ?_⟩
  · simpa [scale, regular, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M : Mat R => M 0 1) h
  · simpa [scale, regular, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M : Mat R => M 1 1) h
  · simpa [cont, scale, regular, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg (fun M : Mat R => M 0 0) h

/-- Norm of the quadratic power, valid before any evaluation in a number field. -/
theorem coefficient_norm (a f s : R) (k j : ℕ) (hs : 1+a*s = f+a^2*f^k) :
    let c := (coefficients a s (f^k) j).1
    let d := (coefficients a s (f^k) j).2
    c^2+s*c*d-f^k*d^2 = f^j := by
  induction j with
  | zero => simp [coefficients]
  | succ j ih =>
    dsimp only [coefficients, Prod.fst, Prod.snd]
    dsimp only at ih
    rw [pow_succ f j, ← ih]
    linear_combination ((coefficients a s (f^k) j).1^2 +
      s*(coefficients a s (f^k) j).1*(coefficients a s (f^k) j).2 -
      f^k*(coefficients a s (f^k) j).2^2)*hs

/-- Evaluate the integral quadratic recurrence in any ring containing a root. -/
theorem eval_coefficients (a s h z : R) (hz : z^2=s*z+h) (j : ℕ) :
    (1+a*z)^j = (coefficients a s h j).1 + (coefficients a s h j).2*z := by
  induction j with
  | zero => simp [coefficients]
  | succ j ih =>
    rw [pow_succ, ih]
    dsimp only [coefficients, Prod.fst, Prod.snd]
    linear_combination a*(coefficients a s h j).2*hz

/-- The actual word supplies the quadratic kth power without a power hypothesis. -/
theorem word_integral_power (a f s z : R) (k : ℕ) (hs : 1+a*s=f+a^2*f^k)
    (hz : z^2=s*z+f^k) :
    (1+a*z)^k = (z-s)*(wordPrefix a f k k 0 1 + cont a f k k*z) := by
  obtain ⟨hd,_,ht⟩ := word_coefficients a f s k hs
  rw [eval_coefficients a s (f^k) z hz k, hd]
  linear_combination -cont a f k k*hz - ht

/-- Homogenized consecutive Appell polynomials. -/
def appell (K a T : R) : ℕ → R
  | 0 => 1
  | 1 => K
  | n+2 => (2*K+T*a)*appell K a T (n+1) - (K^2+T*K*a-a^2)*appell K a T n

private theorem transfer (P K a T Q f : R) (s : ℕ → R) (k : ℕ)
    (h0 : s 0 = P) (h1 : s 1 = K)
    (hrec : ∀ j, j+2 ≤ k+1 → s (j+2) = Q*s (j+1)-f*s j)
    (hs : 2*K+T*a = P*Q) (hn : K^2+T*K*a-a^2 = f*P^2)
    (n : ℕ) (hidx : n ≤ k) : appell K a T (n+1) = P^n * s (n+1) := by
  suffices ∀ j, j ≤ k → P*appell K a T j = P^j*s j ∧ appell K a T (j+1) = P^j*s (j+1) from
    (this n hidx).2
  intro j hj
  induction j with
  | zero => simp [appell, h0, h1]
  | succ j ih =>
    obtain ⟨hprev, hcur⟩ := ih (by omega)
    constructor
    · rw [hcur, pow_succ]; ring
    · change (2*K+T*a)*appell K a T (j+1) - (K^2+T*K*a-a^2)*appell K a T j = _
      rw [hs, hn, hrec j (by omega), hcur]
      linear_combination -(f*P)*hprev

/-- The extra initial value gives a uniform recurrence through the empty prefix. -/
def extendedCont (a f : R) (k : ℕ) : ℕ → R
  | 0 => 1
  | j+1 => cont a f k j

section Domain
variable [IsDomain R]

private theorem extended_recurrence (a f : R) (hf : f ≠ 0) (m j : ℕ) (hj : j ≤ m) :
    extendedCont a f (m+1) j =
    trCore a f (m+1)*extendedCont a f (m+1) (j+1) - f*extendedCont a f (m+1) (j+2) := by
  cases j with
  | zero => simp [extendedCont, wordPrefix, cont, pair, digit, trCore, pow_succ]; ring
  | succ i => exact prefix_recurrence a f hf (m+1) i (by omega)

/-- The norm-minus-one identity for the actual continuant denominator. -/
theorem pell (a f s : R) (hf : f ≠ 0) (k : ℕ) (hs : 1+a*s = f+a^2*f^k) :
    let P := cont a f k k
    let D := wordPrefix a f k k 0 1
    let C := wordPrefix a f k k 1 1
    P*C-D^2=1 ∧ s*D+C=f^k*P := by
  obtain ⟨hd,hc,ht⟩ := word_coefficients a f s k hs
  dsimp only at hd hc ht ⊢
  rw [hc, hd]
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero k hf)
    have hn := coefficient_norm a f s k k hs
    dsimp only at hn
    linear_combination (coefficients a s (f^k) k).1*ht + hn
  · linear_combination -ht

/-- The Pell trace discriminant at every half-length. -/
theorem trace_discriminant (a f s : R) (hf : f ≠ 0) (k : ℕ)
    (hs : 1+a*s=f+a^2*f^k) :
    let P := cont a f k k
    let D := wordPrefix a f k k 0 1
    (s*P+2*D)^2+4 = (s^2+4*f^k)*P^2 := by
  let P := cont a f k k
  let D := wordPrefix a f k k 0 1
  let C := wordPrefix a f k k 1 1
  have h := pell a f s hf k hs
  change P*C-D^2=1 ∧ s*D+C=f^k*P at h
  change (s*P+2*D)^2+4=(s^2+4*f^k)*P^2
  linear_combination 4*P*h.2 - 4*h.1

/-- Every intermediate homogenized Appell value is a power of P times an
actual prefix continuant. The half-length is k=m+1 and the Appell index is n+1.
At n=m and n=m+1 the prefix factor is one. -/
theorem appell_word (a r : R) (m n : ℕ) (hf : 1+a*r ≠ 0) (hn : n ≤ m+1) :
    let k := m+1
    let f := 1+a*r
    let s := a*f^k+r
    let P := cont a f k k
    let D := wordPrefix a f k k 0 1
    let K := P-a*D
    let T := s*P+2*D
    appell K a T (n+1) = P^n * extendedCont a f k (k-n) := by
  let k := m+1
  let f := 1+a*r
  let s := a*f^k+r
  let P := cont a f k k
  let D := wordPrefix a f k k 0 1
  let C := wordPrefix a f k k 1 1
  let K := P-a*D
  let T := s*P+2*D
  let Q := trCore a f k
  have hbase : 1+a*s = f+a^2*f^k := by dsimp only [s, f]; ring
  have hcenter := pell a f s hf k hbase
  change P*C-D^2=1 ∧ s*D+C=f^k*P at hcenter
  have hsum : 2*K+T*a = P*Q := by
    dsimp only [K, T, Q, trCore]
    linear_combination P*hbase
  have hnorm : K^2+T*K*a-a^2 = f*P^2 := by
    dsimp only [K,T]
    linear_combination P^2*hbase - a^2*P*hcenter.2 + a^2*hcenter.1
  let seq := fun i : ℕ => extendedCont a f k (k+1-i)
  have h0 : seq 0 = P := by simp [seq, extendedCont, P]
  have h1 : seq 1 = K := by
    change extendedCont a f k (k+1-1) = K
    simpa [k, K, P, D, extendedCont] using (penultimate a f hf m).symm
  have hrec (i : ℕ) (hi : i+2 ≤ k+1) : seq (i+2) = Q*seq (i+1)-f*seq i := by
    have hb : k+1-(i+2) ≤ m := by dsimp [k] at *; omega
    have hr := extended_recurrence a f hf m (k+1-(i+2)) hb
    have h_1 : k+1-(i+2)+1 = k+1-(i+1) := by omega
    have h_2 : k+1-(i+2)+2 = k+1-i := by omega
    rw [h_1, h_2] at hr
    exact hr
  change appell K a T (n+1) = P^n*extendedCont a f k (k-n)
  simpa [seq] using transfer P K a T Q f seq k h0 h1 hrec hsum hnorm n hn

end Domain
end PellAppellWords

namespace PellAppellWords
section Specialization
variable {R S : Type*} [CommRing R] [CommRing S]

private theorem wordEntry_map (g : R →+* S) (a f : R) (k j : ℕ) (u v : Fin 2) :
    g (wordPrefix a f k j u v) = wordPrefix (g a) (g f) k j u v := by
  induction j generalizing u v with
  | zero =>
    fin_cases u <;> fin_cases v <;> simp [wordPrefix]
  | succ j ih =>
    have hp (i l : Fin 2) : g (pair a f j (k-(j+1)) i l) =
        pair (g a) (g f) j (k-(j+1)) i l := by
      fin_cases i <;> fin_cases l <;> simp [pair, digit]
    simp only [wordPrefix, Matrix.mul_apply, Fin.sum_univ_two, map_mul, map_add, ih, hp]

private theorem appell_map (g : R →+* S) (x a t : R) (n : ℕ) :
    g (appell x a t n) = appell (g x) (g a) (g t) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [appell]
  | one => simp [appell]
  | more n h₀ h₁ => simp [appell, h₀, h₁, map_ofNat]

private theorem extendedCont_map (g : R →+* S) (a f : R) (k j : ℕ) :
    g (extendedCont a f k j) = extendedCont (g a) (g f) k j := by
  cases j with
  | zero => simp [extendedCont]
  | succ j => exact wordEntry_map g a f k j 0 0

/-- Universal polynomial specialization, including F=0 and rings with nilpotents. -/
theorem appell_word_all (a r : R) (m n : ℕ) (hn : n ≤ m+1) :
    let k := m+1
    let f := 1+a*r
    let s := a*f^k+r
    let P := cont a f k k
    let D := wordPrefix a f k k 0 1
    let K := P-a*D
    let T := s*P+2*D
    appell K a T (n+1) = P^n * extendedCont a f k (k-n) := by
  let X : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let Y : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  let g : MvPolynomial (Fin 2) ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![a,r]
  have hX : g X = a := by simp [g, X, MvPolynomial.eval₂Hom_X']
  have hY : g Y = r := by simp [g, Y, MvPolynomial.eval₂Hom_X']
  have hf : 1+X*Y ≠ 0 := by
    intro h
    have h' := congrArg MvPolynomial.constantCoeff h
    simp [X, Y] at h'
  have h := appell_word X Y m n hf hn
  dsimp only at h ⊢
  simpa only [appell_map, extendedCont_map, cont, wordEntry_map, map_add, map_sub, map_pow,
    map_mul, map_one, map_ofNat, hX, hY] using congrArg g h

end Specialization
end PellAppellWords

#print axioms PellAppellWords.cleared_center
#print axioms PellAppellWords.word_power
#print axioms PellAppellWords.word_integral_power
#print axioms PellAppellWords.trace_discriminant
#print axioms PellAppellWords.appell_word
#print axioms PellAppellWords.appell_word_all
