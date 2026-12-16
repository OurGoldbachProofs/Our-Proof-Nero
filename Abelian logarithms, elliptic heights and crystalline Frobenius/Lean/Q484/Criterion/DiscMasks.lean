import Q484.Criterion.DiscBadCount
import Q484.Local.DiscReceivingRows
import Q484.Local.PlaceIndex

namespace Q484.Criterion
open Q484.Local Q484.Readout Q484.Division NumberField IsDedekindDomain Finset
open scoped Classical Fin.CommRing

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    {place : Ideal (𝓞 K)} [place.IsMaximal] {n N : ℕ} [NeZero N]

noncomputable def discPermutation
    (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)
    (w : Ideal (𝓞 F)) : Equiv.Perm (FullGrid (Fin n) N) :=
  if hw : w ∈ primesOverFinset place (𝓞 F) then discShear (b ⟨w,hw⟩) else 1

@[simp] theorem discPermutation_apply
    (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)
    (w : ↥(primesOverFinset place (𝓞 F))) :
    discPermutation b w.val = discShear (b w) := by
  simp [discPermutation,w.property]

theorem discMasks
    (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)
    (accept : ↥(primesOverFinset place (𝓞 F)) → FullGrid (Fin n) N → Prop)
    (q : ℕ)
    (h : ∀ w y, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ accept w (y + gridTorsionEmbed (Fin n) N a)).card * q ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N)) :
    let accept₁ := fun v => accept ((receivingIndex F place).symm v)
    (∀ v y, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ accept₁ v (y + gridTorsionEmbed (Fin n) N a)).card * q ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
    ∀ w, (univ.filter fun y => ¬ accept w (discPermutation b w.val y)).card * q ≤
      Fintype.card (FullGrid (Fin n) N) := by
  intro accept₁
  exact ⟨fun v => h ((receivingIndex F place).symm v),
    fun w => discBadCount (accept w) (h w) (discPermutation b w.val)⟩

end Q484.Criterion
