import Q473Plus.DerivedRange
import Q473Plus.Surface.BlockDual
import Q473Plus.Surface.BlockReindex
namespace Q473Plus
open Surface Matrix
variable (R : Type*) [CommRing R] (n : ℕ)

def wordEmbed : blockGSp R n →* Matrix.GeneralLinearGroup (Fin (2*n)) R :=
  (blockGL R n).symm.toMonoidHom.comp (blockGSp R n).subtype

def wordProject (g : Matrix.GeneralLinearGroup (Fin (2*n)) R) :=
  (blockGL R n g).val.transpose

theorem word_dual_range (U : Subgroup (blockGSp R n)) (h : ℕ) :
    (fun u : (U.map (blockDual R n).toMonoidHom).map (wordEmbed R n) =>
      wordProject R n u.val) ''
      (Subgroup.derivedSeries ((U.map (blockDual R n).toMonoidHom).map (wordEmbed R n)) h : Set _) =
    (fun u : U => u.val.val.val) '' (Subgroup.derivedSeries U h : Set U) := by
  let ρ := (wordEmbed R n).comp ((blockDual R n).toMonoidHom.comp U.subtype)
  have hr : ρ.range = (U.map (blockDual R n).toMonoidHom).map (wordEmbed R n) := by
    rw [Subgroup.map_map]
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.val,y.property,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
  rw [← derived_range_project ρ _ hr h (wordProject R n)]
  have e (u : U) : wordProject R n (ρ u) = (u⁻¹ : U).val.val.val := by
    change (blockGL R n ((blockGL R n).symm (blockDual R n u.val).val)).val.transpose = _
    rw [MulEquiv.apply_symm_apply]
    exact transpose_transpose (u.val.val⁻¹).val
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u⁻¹,(Subgroup.derivedSeries U h).inv_mem hu,(e u).symm⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u⁻¹,(Subgroup.derivedSeries U h).inv_mem hu,by simpa only [inv_inv] using e u⁻¹⟩

theorem word_dual_open [TopologicalSpace R] (U : Subgroup (blockGSp R n))
    (op : IsOpen (U : Set (blockGSp R n))) :
    IsOpen (U.map (blockDual R n).toMonoidHom : Set (blockGSp R n)) := by
  have eq : (U.map (blockDual R n).toMonoidHom : Set (blockGSp R n)) =
      blockDual R n ⁻¹' (U : Set (blockGSp R n)) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change blockDual R n (blockDual R n y) ∈ U
      rwa [blockDual_involutive R n y]
    · exact fun hx => ⟨_,hx,blockDual_involutive R n x⟩
  rw [eq]
  exact op.preimage (blockDual_continuous R n)
end Q473Plus

