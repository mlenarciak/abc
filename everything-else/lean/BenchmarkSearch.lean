import BenchmarkEffective

/-! Exact finite searches, with separate bounds for practical checks. -/
namespace TwoNorms.Benchmark
open Finset

def findHits (b : ℕ) : Finset ℕ :=
  (range (F b + 1)).filter (fun h => h^2 ∣ F b ∧ (29^b)^3 ≤ h^4)

theorem mem_findHits {b h : ℕ} : h ∈ findHits b ↔ Hits b h := by
  rw [findHits, mem_filter, mem_range]
  refine ⟨fun h => h.2, fun hh => ⟨?_, hh⟩⟩
  have H := Nat.le_of_dvd (F_pos b) hh.1
  have := Nat.le_self_pow (by decide : 2 ≠ 0) h
  omega

def primeHits (b : ℕ) : Finset ℕ :=
  (F b).primeFactors.filter (fun p => p^2 ∣ F b ∧ (29^b)^3 ≤ p^4)

theorem mem_primeHits {b p : ℕ} : p ∈ primeHits b ↔ p.Prime ∧ Hits b p := by
  rw [primeHits, mem_filter, Nat.mem_primeFactors]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨hp, hh⟩ => ⟨⟨hp, ?_, (F_pos b).ne'⟩, hh⟩⟩
  exact dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hh.1

def searchRows (limit : ℕ) : Finset (ℕ × ℕ) :=
  (range limit).biUnion fun j => (primeHits (227+256*j)).image (fun p => (j,p))

theorem mem_searchRows {limit j p : ℕ} :
    (j,p) ∈ searchRows limit ↔ j < limit ∧ p.Prime ∧ Hits (227+256*j) p := by
  simp [searchRows, mem_primeHits, and_assoc]

/-- Search exactly the possible row indices within the height cutoff. -/
def completeSearch (height : ℕ) : Finset (ℕ × ℕ) :=
  searchRows ((height - 6*227 + 1535)/1536)

theorem completeSearch_spec (hlog : LogRadicalBound) (j p : ℕ) :
    (j,p) ∈ completeSearch (tower 170667) ↔
      p.Prime ∧ p^2 ∣ 169 * (29^(227+256*j))^2 + 1 ∧ (29^(227+256*j))^3 ≤ p^4 := by
  rw [completeSearch, mem_searchRows]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hb := index_of_log_radical hlog (b := 227+256*j) (h := p) h.2
  omega

#print axioms mem_findHits
#print axioms mem_primeHits
#print axioms completeSearch_spec

end TwoNorms.Benchmark
