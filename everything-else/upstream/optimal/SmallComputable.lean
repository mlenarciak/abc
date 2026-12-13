import OptimalBridge

/-!
Computability of the reduced search. We use the candidate and comparison
operations and the list lemmas in OpenAI's Effective.PrimitiveRecursion.
-/
namespace ABCHeight.Direct
open OAI.NumberTheory.ABC.Effective Primrec

lemma primrec_small_bound : Primrec₂ ABCHeight.Direct.cutoff := by
  have pow₂ : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have top : Primrec fun x : ℕ × ℕ => 1440000*x.2 + 1235716*x.1 :=
    nat_add.comp (nat_mul.comp (const _) snd) (nat_mul.comp (const _) fst)
  have quo := nat_div.comp (nat_sub.comp top (const 1)) (nat_mul.comp (const 346573) fst)
  have ix := nat_max.comp (const 38) (nat_add.comp quo (const 1))
  have digits := pow₂.comp (const 2) (pow₂.comp (pow₂.comp (const 2) ix) (const 50))
  exact pow₂.comp (const 3) (pow₂.comp (const 2) (pow₂.comp digits (const 3)))

lemma primrec_small_winners : Primrec₂ reducedWinners := by
  let L := fun x : ℕ × ℕ => candidates (ABCHeight.Direct.cutoff x.1 x.2)
  have hL : Primrec L := primrec_candidates.comp (primrec_small_bound.comp fst snd)
  have cmp : PrimrecRel fun u (y : RawTriple × (ℕ × ℕ)) =>
      compareLE y.2.1 y.2.2 u y.1 = true :=
    Primrec.eq.comp (primrec_compareLE (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))
      fst (fst.comp snd)) (const true)
  have wins : PrimrecRel fun t (x : ℕ × ℕ) =>
      (L x).all (fun u => compareLE x.1 x.2 u t) = true :=
    (cmp.forall_mem_list.comp (hL.comp snd) Primrec.id).of_eq (fun _ => List.all_eq_true.symm)
  exact Primrec₂.mk (by
    simpa only [reducedWinners, L, id_eq, Bool.decide_eq_true] using
      wins.listFilter.comp hL Primrec.id)

lemma primrec_small_power : Primrec₂ smallPower := by
  have select₀ : Primrec fun l : List RawTriple => l.headD base := by
    simp only [List.headD_eq_head?_getD]
    exact option_getD.comp list_head? (const _)
  exact primrec_powerCode fst snd (select₀.comp (primrec_small_winners.comp fst snd))

theorem small_computable :
    Primrec₂ ABCHeight.Direct.cutoff ∧ Primrec₂ reducedWinners ∧ Primrec₂ smallPower ∧
    Primrec (fun x : ℕ × (ℕ × ℕ) × ℕ => dyadic x.1 x.2.1 x.2.2) :=
  ⟨primrec_small_bound, primrec_small_winners, primrec_small_power, primrec_dyadic⟩

#print axioms small_computable

end ABCHeight.Direct
