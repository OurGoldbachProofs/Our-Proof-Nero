import Q473Plus.SymplecticWordGroup
import Q473Plus.WordPair
import Q473Plus.Elliptic.WordFull
import Q473Plus.Surface.BlockForm
namespace Q473Plus
open Surface Matrix Exact.Words
variable {p n r : ℕ} [Fact p.Prime]

theorem word_open_range {H : Type*} [Group H] [TopologicalSpace H]
    (b : H →* blockGSp ℤ_[p] n) (s : Function.Surjective b) (c : Continuous b)
    (U : Subgroup (blockGSp ℤ_[p] n)) (op : IsOpen (U : Set (blockGSp ℤ_[p] n))) :
    ∃ V : Subgroup H, IsOpen (V : Set H) ∧ ∀ h,
      (fun u : V.map ((wordEmbed ℤ_[p] n).comp b) => wordProject ℤ_[p] n u.val) ''
        (Subgroup.derivedSeries (V.map ((wordEmbed ℤ_[p] n).comp b)) h : Set _) =
      (fun u : U => u.val.val.val) '' (Subgroup.derivedSeries U h : Set U) := by
  let W := U.map (blockDual ℤ_[p] n).toMonoidHom
  refine ⟨W.comap b,(word_dual_open ℤ_[p] n U op).preimage c,?_⟩
  intro h
  have eq : (W.comap b).map ((wordEmbed ℤ_[p] n).comp b) = W.map (wordEmbed ℤ_[p] n) := by
    rw [← Subgroup.map_map,Subgroup.map_comap_eq_self_of_surjective s]
  let image := fun (S : Subgroup (Matrix.GeneralLinearGroup (Fin (2*n)) ℤ_[p])) =>
    (fun u : S => wordProject ℤ_[p] n u.val) '' (Subgroup.derivedSeries S h : Set S)
  exact (congrArg image eq).trans (word_dual_range ℤ_[p] n U h)

theorem word_closed_matrix {U : Subgroup (blockGSp ℤ_[p] n)} {h : ℕ} {z : blockGSp ℤ_[p] n}
    (hz : z ∈ closure (U.subtype '' (Subgroup.derivedSeries U h : Set U))) :
    z.val.val ∈ closure ((fun u : U => u.val.val.val) '' (Subgroup.derivedSeries U h : Set U)) := by
  have c : Continuous (fun u : blockGSp ℤ_[p] n => u.val.val) :=
    Units.continuous_val.comp continuous_subtype_val
  have e := image_closure_subset_closure_image c
    (Set.mem_image_of_mem (fun u : blockGSp ℤ_[p] n => u.val.val) hz)
  rw [Set.image_image] at e
  exact e
end Q473Plus


