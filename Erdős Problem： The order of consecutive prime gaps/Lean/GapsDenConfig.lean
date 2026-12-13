import GapsDenBoxes
import GapsDenExample
import GapsFixedCount
import GapsFixedWindow
import GapsSteps
import GapsFixedPartition
open Finset Filter
namespace Gaps.Density
open Gaps.Fixed

theorem configurations {B : ℕ} (hB : 0 < B) {R : ℝ} (hR : 1 < R)
    (π : Equiv.Perm (Fin 3)) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ᶠ y : ℕ in atTop, ∃ S : Finset (Finset ℕ),
      c * (y:ℝ)^(100*B) ≤ S.card ∧ ∀ H ∈ S, H ∈ (range (y+1)).powersetCard (100*B) ∧
        ∃ h : Fin (100*B) → ℕ, StrictMono h ∧ H = univ.image h ∧ Admissible h ∧
          ∃ parts : Fin 100 → Finset (Fin (100*B)), (∀ i, (parts i).card * 100 = 100*B) ∧
            (∀ i, ∃! j, i ∈ parts j) ∧ ∀ n : ℕ, Clean h n → TwoBlocks 3 parts (selected h n) →
              ∃ p : ℕ, n ≤ p ∧ p ≤ n+y ∧ ∃ d : Fin 3 → ℕ, Realizes p d ∧ HasOrder d π ∧
                Separated R d ∧ (∀ i, δ*y < (d i : ℝ)) ∧ (∑ i, (d i : ℝ)) < y := by
  obtain ⟨rev,dec,p,_,force⟩ := forced_pattern π (Gaps.Fixed.count (le_refl 3))
  obtain ⟨e,lay⟩ := exists_layout (100*B) B hB dec
  obtain ⟨c,δ,hc,hd,ev⟩ := boxes (by positivity) hR rev lay.inj
  refine ⟨c,δ,hc,hd,?_⟩
  filter_upwards [ev] with y hy
  obtain ⟨S,card,good⟩ := hy
  refine ⟨S,card,?_⟩
  intro H mem
  obtain ⟨sub,h,mono,eq,dvd,gap,upper,U,dom,mir⟩ := good H mem
  refine ⟨sub,h,mono,eq,?_,blocks B rev,blocks_size rfl hB rev,blocks_part rfl hB rev,?_⟩
  · exact admissible_of_dvd (fun q hq le i => dvd_trans (Nat.dvd_factorial hq.pos le) (dvd i))
  intro n clean two
  obtain ⟨I,σ,inc,sel,step,ord,sep,pat⟩ := window hR dom mir lay two p
  have bound : h (I 0) < y := by exact_mod_cast upper (I 0)
  refine ⟨n+h (I 0),Nat.le_add_right _ _,Nat.add_le_add_left bound.le _,_,
    realizes_of_step mono clean inc sel step,?_,sep,
    fun i => gap _ _ (inc Fin.castSucc_lt_succ),sum_three h mono I inc y upper⟩
  rwa [← force σ pat]
#print axioms configurations
end Gaps.Density

