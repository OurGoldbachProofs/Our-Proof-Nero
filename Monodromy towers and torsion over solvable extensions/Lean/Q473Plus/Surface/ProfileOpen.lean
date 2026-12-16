import Q473Plus.Surface.LocalBounds
import Q473Plus.Surface.LocalPreimage
import Q473Plus.Surface.Profile

namespace Q473Plus.Surface
open NormedSpace Filter Topology
variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]

set_option maxHeartbeats 1400000 in
theorem profile_open_subgroup (bch : SurfaceBCH p) (D c a b v w e f q : ℤ_[p]) (L : ℕ)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) (hq : 2*q = 1) (hc : c ∣ (p : ℤ_[p])^L) :
    ∀ᶠ j : ℕ in atTop,
    ∀ (F : (SurfaceEnd p)ˣ)
      (_ : ∀ X, F.val (rationalVector p X) = rationalVector p
        (symplecticBasis D ((p : ℤ_[p])^L) v w e f q (pow_ne_zero L (NeZero.ne _)) he hf hq X).val)
      (ι : G →* (SurfaceEnd p)ˣ), Function.Injective ι → Continuous ι →
    (∀ᶠ g in 𝓝 (1 : G), ∃ N : Module.End ℤ_[p] (Fin 4 → ℤ_[p]),
      standardSimLie N ∧ exp (chartOperator F ((p : ℤ_[p])^(j+6*L) • N)) = (ι g).val) →
    ∀ U : Subgroup (SurfaceEnd p)ˣ,
    (∀ g : (SurfaceEnd p)ˣ, g ∈ U ↔
      ∃ x ∈ (scaledF D ((p : ℤ_[p])^L) c a b p j).map (rationalOperator p), exp x = g.val) →
    U ≤ ι.range →
    (∀ g : (SurfaceEnd p)ˣ, (∃ x ∈ scalarLattice p j, exp x = g.val) → g ∈ ι.range) →
    ∃ V : Subgroup G, IsOpen (V : Set G) ∧ (∀ x : V, ∃ y : V, y^2 = x) ∧
      U ≤ (V.map ι).topologicalClosure ∧
      (V.map ι).topologicalClosure ≤ U ⊔ Subgroup.center (SurfaceEnd p)ˣ := by
  obtain ⟨I,J,hr,P,nbhd,small,left,_⟩ := bch
  filter_upwards [op_small P nbhd,scalar_small P nbhd] with j sub scal
  intro F hF ι inj ct chart U mem image center
  have sm := fun (x : SurfaceEnd p) (hx : x ∈ scalarLattice p j) => small x (scal hx)
  obtain ⟨Z,central,mz⟩ := scalar_group hr j sm (fun x hx => left x (scal hx))
  have inside : U ⊔ Z ≤ ι.range := sup_le image (fun g hg => center g ((mz g).mp hg))
  have smallU := fun (x : SurfaceEnd p) (hx : x ∈ (scaledF D ((p : ℤ_[p])^L) c a b p j).map (rationalOperator p)) => small x (sub D ((p : ℤ_[p])^L) c a b hx)
  have op := open_local_preimage D c a b v w e f q L j he hf hq hc F hF ι chart U Z mem mz smallU sm
  let V : OpenSubgroup G := ⟨(U ⊔ Z).comap ι,op⟩
  exact ⟨V.toSubgroup,op,squares_preimage ι inj U Z central inside
    (exp_square q hq _ smallU U mem) (exp_square q hq _ sm Z mz),
    local_image_bounds ι ct U Z central inside V.isClosed _ rfl⟩

end Q473Plus.Surface

