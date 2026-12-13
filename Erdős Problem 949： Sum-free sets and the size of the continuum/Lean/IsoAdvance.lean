import IsoEquiv
import IsoImage
import IsoStart
import IsoStep
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Iso
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
    {X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (A : Presentation N X) (B : Presentation N Y)
    {Q : N → N → Prop} (hq : Lines (A.prod B) Q)

include hq in
theorem add_pair {H : N}
    (valid : Valid (A.prod B).U ((A.prod B).e 0) (A.prod B).add Q H)
    (zero : (A.prod B).e 0 ∈ₘ H)
    {x y : N} (hx : x ∈ₘ A.U) (hy : y ∈ₘ B.U)
    (fx : ∀ z, z ∈ₘ H → fstM z ≠ x) (fy : ∀ z, z ∈ₘ H → sndM z ≠ y) :
    ∃ K : N, H ⊆ₘ K ∧ Valid (A.prod B).U ((A.prod B).e 0) (A.prod B).add Q K ∧
      opairM x y ∈ₘ K ∧ (∀ μ, IsInfCardinalM μ → CardLeM H μ → CardLeM K μ) := by
  obtain ⟨a,rfl⟩ := (A.rep _).mp hx
  obtain ⟨b,rfl⟩ := (B.rep _).mp hy
  let L := {p : X × Y | (A.prod B).e p ∈ₘ H}
  have rep : ∀ z, z ∈ₘ H ↔ ∃ p ∈ L, (A.prod B).e p = z := by
    intro z
    constructor
    · intro hz
      obtain ⟨p,rfl⟩ := ((A.prod B).rep z).mp (valid.1 _ hz)
      exact ⟨p,hz,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact hp
  obtain ⟨hz,ha,hr,hc⟩ := (valid_iff A B hq.spec H L rep).mp ⟨valid,zero⟩
  have fresh : ∀ p ∈ L, p.1 ≠ a ∧ p.2 ≠ b := by
    intro p hp
    exact ⟨fun h => fx _ hp ((A.fst B p).trans (congrArg A.e h)),
      fun h => fy _ hp ((A.snd B p).trans (congrArg B.e h))⟩
  obtain ⟨sub,mem,ha',hr',hc'⟩ := extend_line L hz ha hr hc (a,b) fresh
  obtain ⟨K,hK,size⟩ := image_line (A.prod B) hq H valid.1 (a,b)
  let T := {w : X × Y | ∃ p ∈ L, ∃ r : ℚ, p + r • (a,b) = w}
  have repK : ∀ z, z ∈ₘ K ↔ ∃ p ∈ T, (A.prod B).e p = z := by
    intro z
    rw [hK]
    constructor
    · rintro ⟨p,hp,r,rfl⟩
      exact ⟨_,⟨p,hp,r,rfl⟩,rfl⟩
    · rintro ⟨w,⟨p,hp,r,rfl⟩,rfl⟩
      exact ⟨p,hp,r,rfl⟩
  refine ⟨K,?_,((valid_iff A B hq.spec K T repK).mpr ⟨sub hz,ha',hr',hc'⟩).1,
    (repK _).mpr ⟨(a,b),mem,rfl⟩,size⟩
  intro z h
  obtain ⟨p,hp,rfl⟩ := (rep z).mp h
  exact (repK _).mpr ⟨p,sub hp,rfl⟩

include hq in
theorem advance {κ i₁ i₂ : N} (hk : IsCardinalM κ)
    (h₁ : IsBijM i₁ κ A.U) (h₂ : IsBijM i₂ κ B.U)
    (i : N) (hi : i ∈ₘ κ) (H : N)
    (valid : Valid (A.prod B).U ((A.prod B).e 0) (A.prod B).add Q H)
    (small : ∃ μ : N, IsInfCardinalM μ ∧ μ ∈ₘ κ ∧ CardLeM H μ) :
    ∃ K : N, K ⊆ₘ (A.prod B).U ∧
      RawStep (A.prod B).U ((A.prod B).e 0) i₁ i₂ (A.prod B).add Q i H K := by
  obtain ⟨μ,inf,lt,size⟩ := small
  obtain ⟨J,subJ,vJ,zJ,bJ⟩ := seed (A.prod B) hq.spec valid
  have left : ∃ L : N, J ⊆ₘ L ∧
      Valid (A.prod B).U ((A.prod B).e 0) (A.prod B).add Q L ∧
      (∃ z, z ∈ₘ L ∧ fstM z = (i₁ ⬝ₘ i)) ∧
      (∀ ν, IsInfCardinalM ν → CardLeM J ν → CardLeM L ν) := by
    by_cases h : ∃ z, z ∈ₘ J ∧ fstM z = (i₁ ⬝ₘ i)
    · exact ⟨J,subM_refl _,vJ,h,fun _ _ h => h⟩
    obtain ⟨y,hy,fy⟩ := outside_projection hk lt (show CardEqM κ B.U from ⟨i₂,h₂⟩)
      (bJ μ inf size) sndM defFn1_sndM
    obtain ⟨L,subL,vL,mem,bL⟩ := add_pair A B hq vJ zJ (appM_mem h₁.1.1 hi) hy
      (fun z hz e => h ⟨z,hz,e⟩) fy
    exact ⟨L,subL,vL,⟨_,mem,fstM_opairM _ _⟩,bL⟩
  obtain ⟨L,subL,vL,⟨u,hu,eu⟩,bL⟩ := left
  have right : ∃ K : N, L ⊆ₘ K ∧
      Valid (A.prod B).U ((A.prod B).e 0) (A.prod B).add Q K ∧
      (∃ z, z ∈ₘ K ∧ sndM z = (i₂ ⬝ₘ i)) ∧
      (∀ ν, IsInfCardinalM ν → CardLeM L ν → CardLeM K ν) := by
    by_cases h : ∃ z, z ∈ₘ L ∧ sndM z = (i₂ ⬝ₘ i)
    · exact ⟨L,subM_refl _,vL,h,fun _ _ h => h⟩
    obtain ⟨x,hx,fx⟩ := outside_projection hk lt (show CardEqM κ A.U from ⟨i₁,h₁⟩)
      (bL μ inf (bJ μ inf size)) fstM defFn1_fstM
    obtain ⟨K,subK,vK,mem,bK⟩ := add_pair A B hq vL (subL _ zJ) hx (appM_mem h₂.1.1 hi)
      fx (fun z hz e => h ⟨z,hz,e⟩)
    exact ⟨K,subK,vK,⟨_,mem,sndM_opairM _ _⟩,bK⟩
  obtain ⟨K,subK,⟨sub,_,ha,hr,hc⟩,cover,bK⟩ := right
  exact ⟨K,sub,(fun _ h => subK _ (subL _ (subJ _ h))),subK _ (subL _ zJ),ha,hr,hc,
    ⟨u,subK u hu,eu⟩,cover,fun ν hν s => bK ν hν (bL ν hν (bJ ν hν s))⟩

#print axioms advance
end E949.Iso
