import Q484.Signed.KummerRationalPlaces
import Q484.Signed.Restriction

namespace Q484.Signed
open Q484.Height WeierstrassCurve.Affine
open scoped Classical
local notation "Ω" => AlgebraicClosure ℚ
local notation "G" => (Ω ≃ₐ[ℚ] Ω)

variable (p : ℕ) [Fact p.Prime]

noncomputable def kummerRationalLocalImage (pl : RationalLocalData)
    (layers : ℕ → Subgroup G) (i : ℕ) : Subgroup G :=
  let vₚ : RationalPlace := some ⟨p,Fact.out⟩
  ((layers i).comap (pl.res vₚ)).map (pl.res vₚ)

theorem kummerRationalLocalImage_le (pl : RationalLocalData)
    (layers : ℕ → Subgroup G) (i : ℕ) :
    kummerRationalLocalImage p pl layers i ≤ layers i := by
  rintro _ ⟨g,hg,rfl⟩
  exact hg

theorem kummerRationalHZero [DecidableEq Ω] (Wq : WeierstrassCurve.Affine ℚ)
    (pl : RationalLocalData) (layers : ℕ → Subgroup G) :
    let vₚ : RationalPlace := some ⟨p,Fact.out⟩
    let E := Point (Wq.baseChange Ω)
    let M := ↥(galoisPrimary p E)
    letI := weierstrassAction Wq Ω
    letI := galoisPrimaryAction p E G
    letI := kummerLocalAction Wq (rationalLocalAction vₚ)
    (∀ i (y : kummerLocalPoints Wq (rationalLocalClosure vₚ)),
      (∀ g : (layers i).comap (pl.res vₚ), g.val • y = y) → p • y = 0 → y = 0) →
    ∀ i (x : M), (∀ g : kummerRationalLocalImage p pl layers i, g.val • x = x) → x = 0 := by
  let vₚ : RationalPlace := some ⟨p,Fact.out⟩
  let E := Point (Wq.baseChange Ω)
  letI := weierstrassAction Wq Ω
  letI := galoisPrimaryAction p E G
  letI := kummerLocalAction Wq (rationalLocalAction vₚ)
  let inc := kummerLocalInc Wq (pl.emb vₚ)
  have inj : Function.Injective inc := Point.map_injective (W' := Wq) (pl.emb vₚ)
  have equiv := kummerLocalEquivariant Wq (pl.res vₚ) (rationalLocalAction vₚ)
    (pl.emb vₚ) (pl.comm vₚ)
  dsimp only
  intro hlocal i x hx
  refine primary_invariants_zero (kummerRationalLocalImage p pl layers i) p ?_ ?_ x hx
  · intro z hz hp
    apply Subtype.ext
    apply inj
    change inc z.val = inc 0
    rw [map_zero]
    apply hlocal i
    · intro g
      have h := hz ⟨pl.res vₚ g.val,⟨g.val,g.property,rfl⟩⟩
      exact (equiv g.val z.val).symm.trans (congrArg inc (congrArg Subtype.val h))
    · rw [← map_nsmul]
      exact (congrArg inc (congrArg Subtype.val hp)).trans (map_zero inc)
  · intro z
    obtain ⟨k,hk⟩ := z.property
    exact ⟨k,Subtype.ext hk⟩

end Q484.Signed
