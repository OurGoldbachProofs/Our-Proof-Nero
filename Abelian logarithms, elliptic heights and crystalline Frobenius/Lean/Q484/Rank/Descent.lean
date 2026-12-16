import Q484.Rank.Milne
import Q484.Geometry.Galois

namespace Q484.Rank

variable {ι P G : Type*} [AddCommGroup P] [Group G] [DistribMulAction G P]

/-- A map prescribed on the two summands by a multiple of an equivariant
map on the first summand and zero on the second commutes with the action.
Taking g to be the identity gives the quasi-projection itself. -/
theorem complement_equivariant {A : Type*} [AddCommGroup A] [DistribMulAction G A]
    (B L : AddSubgroup (ι → P)) (hs : Function.Surjective (complementAddition B L))
    (hB : ∀ σ : G, ∀ x ∈ B, σ • x ∈ B) (hL : ∀ σ : G, ∀ x ∈ L, σ • x ∈ L)
    (f g : (ι → P) →+ A) (hg : ∀ (σ : G) x, g (σ • x) = σ • g x)
    (n : ℕ) (hf : ∀ (a : B) (b : L), f ((a : ι → P) + (b : ι → P)) =
      n • g (a : ι → P)) (σ : G) (x : ι → P) : f (σ • x) = σ • f x := by
  obtain ⟨⟨a,b⟩, rfl⟩ := hs x
  change f (σ • ((a : ι → P) + (b : ι → P))) = σ • f ((a : ι → P) + (b : ι → P))
  have h := hf ⟨_, hB σ a a.property⟩ ⟨_, hL σ b b.property⟩
  change f (σ • (a : ι → P) + σ • (b : ι → P)) = n • g (σ • (a : ι → P)) at h
  rw [smul_add, h, hg, hf]
  let act : A →+ A := {
    toFun := fun y => σ • y
    map_zero' := smul_zero σ
    map_add' := smul_add σ }
  exact (map_nsmul act n (g (a : ι → P))).symm

/-- §11. Geometric factorization through the isogeny and descent of
Galois-invariant geometric morphisms are separate inputs. -/
theorem hasComplementIsogeny_of_galois (B L : AddSubgroup (ι → P))
    (maps geometric : AddSubgroup ((ι → P) →+ P))
    (hs : Function.Surjective (complementAddition B L))
    (hf : Finite (complementAddition B L).ker)
    (hB : ∀ σ : G, ∀ x ∈ B, σ • x ∈ B) (hL : ∀ σ : G, ∀ x ∈ L, σ • x ∈ L)
    (hgeom : ∀ (f : (ι → P) →+ P) (i : ι) (n : ℕ),
      (∀ (a : B) (b : L), f ((a : ι → P) + (b : ι → P)) = n • (a : ι → P) i) →
      f ∈ geometric)
    (hdesc : ∀ f ∈ geometric, (∀ (σ : G) x, f (σ • x) = σ • f x) → f ∈ maps) :
    HasComplementIsogeny B maps := by
  refine ⟨L, hs, hf, ?_⟩
  intro f i n h
  apply hdesc f (hgeom f i n h)
  exact complement_equivariant B L hs hB hL f (Q484.Geometry.detectorProjection i)
    (fun _ _ => rfl) n h

end Q484.Rank
