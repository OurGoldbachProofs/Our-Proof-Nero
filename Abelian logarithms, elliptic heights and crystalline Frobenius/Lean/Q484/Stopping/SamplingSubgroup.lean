import Q484.Stopping.ResidueMap
import Q484.Stopping.CRT
import Q484.Stopping.QuotientMap

namespace Q484.Stopping
open scoped Classical
variable {κ : Type} {N q : ℕ} (e : κ) (pool : Finset ℕ)
    (hqN : q ∣ N) (hd : ∀ l : ↥pool, l.val ∣ N)
    (C : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))

def samplingSubgroup : AddSubgroup (κ → ZMod N) where
  carrier := {v | residueMap κ hqN v e = 0 ∧ ∀ l, residueMap κ (hd l) v ∈ C l}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨hv,hv'⟩ ⟨hw,hw'⟩
    exact ⟨by simp [hv,hw], fun l => by rw [map_add]; exact (C l).add_mem (hv' l) (hw' l)⟩
  neg_mem' := by
    rintro v ⟨hv,hv'⟩
    exact ⟨by simp [hv], fun l => by rw [map_neg]; exact (C l).neg_mem (hv' l)⟩

theorem samplingSubgroup_mem (v : κ → ZMod N) :
    v ∈ samplingSubgroup e pool hqN hd C ↔
      residueMap κ hqN v e = 0 ∧ ∀ l, residueMap κ (hd l) v ∈ C l := Iff.rfl

theorem samplingSubgroup_cast (v : κ → ℤ) :
    (fun i => (v i : ZMod N)) ∈ samplingSubgroup e pool hqN hd C ↔
      (q : ℤ) ∣ v e ∧ ∀ l, (fun i => (v i : ZMod l.val)) ∈ C l := by
  simp only [samplingSubgroup_mem, residueMap_cast, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem samplingSubgroup_index [Fintype κ] [∀ l : ↥pool, Fact l.val.Prime]
    (W : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (hc : ∀ l, IsCompl (W l) (C l)) (w : ℕ) (hw : ∀ l, Module.finrank (ZMod l.val) (W l) = w)
    (p : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hnp : p ∉ pool) (hnq : q ∉ pool) :
    (samplingSubgroup e pool hqN hd C).index = q * (∏ l ∈ pool, l) ^ w ∧
      ¬ p ∣ q * (∏ l ∈ pool, l) ^ w := by
  let a : (κ → ZMod N) →+ ZMod q :=
    { toFun := fun v => residueMap κ hqN v e
      map_zero' := by simp
      map_add' := by intros; simp }
  have ha : Function.Surjective a := by
    intro y
    obtain ⟨v,hv⟩ := residueMap_surjective κ hqN (fun _ => y)
    exact ⟨v,congrFun hv e⟩
  choose f hf hk using fun l => complement_quotient_map (W l) (C l) (hc l) w (hw l)
  let g (l : ℕ) : (κ → ZMod N) →+ (Fin w → ZMod l) :=
    if hl : l ∈ pool then (f ⟨l,hl⟩).comp (residueMap κ (hd ⟨l,hl⟩)) else 0
  have hg (l : ℕ) (hl : l ∈ pool) : Function.Surjective (g l) := by
    rw [show g l = _ from dif_pos hl]
    exact (hf ⟨l,hl⟩).comp (residueMap_surjective κ _)
  have hs (l : ℕ) (hl : l ∈ pool) : l.Prime :=
    (inferInstance : Fact (⟨l,hl⟩ : ↥pool).val.Prime).out
  have heq : samplingSubgroup e pool hqN hd C = a.ker ⊓ pool.inf (fun l => (g l).ker) := by
    ext v
    simp only [samplingSubgroup_mem, AddSubgroup.mem_inf, Finset.inf_eq_iInf,
      AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
    refine and_congr Iff.rfl ⟨?_,?_⟩
    · intro hv l hl
      simp only [g, dif_pos hl, AddMonoidHom.comp_apply]
      exact (hk ⟨l,hl⟩ _).mpr (hv ⟨l,hl⟩)
    · intro hv l
      apply (hk l _).mp
      simpa only [g, dif_pos l.property, AddMonoidHom.comp_apply] using hv l.val l.property
  rw [heq]
  exact stopping_crt_index pool w p q hp hq hpq hnp hnq hs a ha g hg

end Q484.Stopping
