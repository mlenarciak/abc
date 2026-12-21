import LocalSieve

/-!
# Finite part of the two sharp bounds

The odd table examines 30 positive triples. The even table examines
21,200. They check progressions of possible squarefree parts, with
no upper bound on the height of a triangle or on the square factors.
-/

namespace FourMarks

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 16384 in
theorem odd_table : (terms 17 (43129/(11*19))).all (rows oddOK 43129 11 19) = true := by
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 16384 in
theorem even_table : (terms 73 (34472881/(73*73))).all (rows evenOK 34472881 73 73) = true := by
  decide +kernel

private theorem odd_primes : ∀ p ∈ primesOdd, p.Prime ∧ 2 < p := by
  intro p h
  simp only [primesOdd,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> decide +kernel

private theorem even_primes : ∀ p ∈ primesEven, p.Prime ∧ 2 < p := by
  intro p h
  simp only [primesEven,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

variable {X Y Z a b c : ℕ}

theorem forced_odd (h : Classes X Y (2*a) b c) (he : Y^2+Z^2=X^2)
    (hc : X.Coprime Y) (ma : a%24=17) (mb : b%24=11) (mc : c%24=19)
    (ht : a*b*c ≤ 43129) : a = 17 ∧ b = 59 ∧ c = 43 := by
  have t := from_table odd_table (by decide) (by decide) (by decide)
    (by omega : 17 ≤ a) (by omega : 11 ≤ b) (by omega : 19 ≤ c) ma mb mc ht
  have hs := h.test he hc _ odd_primes
  simpa [oddOK,hs,and_assoc] using t

private theorem even_lower {a : ℕ} (hm : a%24=1) (hs : Squarefree a) (hne : a ≠ 1) :
    73 ≤ a ∧ ¬ IsSquare a := by
  have h1 : a ≠ 25 := by rintro rfl; exact (by decide +kernel : ¬ Squarefree (25:ℕ)) hs
  have h2 : a ≠ 49 := by rintro rfl; exact (by decide +kernel : ¬ Squarefree (49:ℕ)) hs
  refine ⟨by omega,?_⟩
  rintro ⟨n,hn⟩
  have he := Nat.isUnit_iff.mp (hs n (by rw [hn]))
  exact hne (by rw [hn,he,one_mul])

theorem forced_even (h : Classes X Y a (2*b) c) (he : Y^2+Z^2=X^2)
    (hc : X.Coprime Y) (ma : a%24=1) (mb : b%24=1) (mc : c%24=1)
    (sa : Squarefree a) (sb : Squarefree b) (sc : Squarefree c)
    (ea : a ≠ 1) (eb : b ≠ 1) (ec : c ≠ 1)
    (ht : a*b*c ≤ 34472881) : a = 313 ∧ b = 241 ∧ c = 457 := by
  obtain ⟨ha,na⟩ := even_lower ma sa ea
  obtain ⟨hb,nb⟩ := even_lower mb sb eb
  obtain ⟨hc',nc⟩ := even_lower mc sc ec
  have t := from_table even_table (by decide) (by decide) (by decide) ha hb hc' ma mb mc ht
  have hs := h.test he hc _ even_primes
  simpa [evenOK,hs,na,nb,nc,and_assoc] using t

end FourMarks

#print axioms FourMarks.odd_table
#print axioms FourMarks.even_table
#print axioms FourMarks.forced_odd
#print axioms FourMarks.forced_even
