import Q484.Spectral.LatticeSweepValue
import Q484.Spectral.LatticeCheckDraw
import Q484.Spectral.LatticeSigns
import Q484.Tensor.LatticeLocalInputs
import Q484.Tensor.LatticeLocalOutputs

namespace Q484.Tensor
open Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

private def atLocation {Y : Type} {B I : Y → Type} (t : Y) (f : B t → I t → ℂ)
    (y : Y) (b : B y) (i : I y) : ℂ :=
  if h : y = t then f (h ▸ b) (h ▸ i) else 1

private theorem prod_atLocation {Y : Type} [Fintype Y] {B I : Y → Type}
    (t : Y) (f : B t → I t → ℂ) (b : ∀ y, B y) (i : ∀ y, I y) :
    (∏ y, atLocation t f y (b y) (i y)) = f (b t) (i t) := by
  rw [Finset.prod_eq_single t]
  · simp [atLocation]
  · intro y _ hy
    simp [atLocation, hy]
  · simp

variable {r R n : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
  (w : latticeDraw c seq)

private def localGate (t : ↥(latticeLocations P))
    (f : latticeBoundaryAlphabet P t → latticeLocalInputs c t → ℂ) :=
  atLocation (B := latticeBoundaryAlphabet P) (I := latticeLocalInputs c) t f

def latticeLocalCoeff (y : ↥(latticeLocations P)) (b : latticeBoundaryAlphabet P y)
    (i : latticeLocalInputs c y) : ℂ :=
  let D := shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w)
  (∏ a, ∏ k : Fin (R^3), ∏ j : ↥((P a).sites.erase (c.star a)),
    ∏ t : ↥(freeChecks R (P a).sites j.val),
      localGate c (latticeReachedLocation (P := P) a ⟨t.val,(Finset.mem_sdiff.mp t.property).1⟩)
        (fun _ u =>
          let v := u a k (Finset.mem_sdiff.mp t.property).1
          portGate (v.2.2 j = v.1 j t.property)) y b i) *
  ((∏ a, ∏ k : Fin (R^3), ∏ j : ↥((P a).sites.erase (c.star a)),
    ∏ t : ↥(freeChecks R (P a).sites j.val),
      localGate c (latticeReachedLocation (P := P) a ⟨t.val,(Finset.mem_sdiff.mp t.property).1⟩)
        (fun d u => portGate ((u a k (Finset.mem_sdiff.mp t.property).1).1 j t.property =
          d a k ⟨j.val,(Finset.mem_erase.mp j.property).2⟩ t.property)) y b i) *
   (∏ a, ∏ k : Fin (R^3), ∏ t : ↥(reachedChecks R (P a).sites),
      localGate c (latticeReachedLocation (P := P) a t)
        (fun _ u =>
          let v := (u a k t.property).2
          portGate ((D a).outCheck k t ((D a).outCell k t v.1) +
            (∑ j : ↥((P a).sites.erase (c.star a)),
              (D a).inCheck k t j ((D a).inCell k t j (v.2 j))) = 0)) y b i) *
   (∏ a, ∏ k : Fin (R^3), ∏ t : ↥(freeChecks R (P a).sites (c.star a)),
      localGate c (latticeReachedLocation (P := P) a ⟨t.val,(Finset.mem_sdiff.mp t.property).1⟩)
        (fun d u => portGate ((u a k (Finset.mem_sdiff.mp t.property).1).2.1 =
          d a k ⟨_,c.mem a⟩ t.property)) y b i) *
   (∏ l : latticeSignLeg c seq,
      let e := l.2.val
      localGate c (latticeReachedLocation (P := P) e.1 e.2.2.1)
        (fun _ u =>
          let v := (u e.1 e.2.1 e.2.2.1.property).2
          let z := if h : e.2.2.2.val = c.star e.1 then
              (latticeCellPerm c seq w e.1 e.2.1 e.2.2.1).symm v.1
            else v.2 ⟨e.2.2.2.val, Finset.mem_erase.mpr ⟨h,e.2.2.2.property⟩⟩
          if (w l.1).2 l.2 z then (-1 : ℂ) else 1) y b i))

set_option maxHeartbeats 1200000 in
theorem latticeLocalCoeff_prod (x : latticeOutputs (chamberPorts P c))
    (z : latticeInputs (chamberPorts P c)) (i : latticeFillings (chamberPorts P c)) :
    (latticeSignedCoeff (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
      (latticeSignBits c seq w) x z i : ℂ) =
      ∏ y, latticeLocalCoeff c seq w y (latticeLocalOutputs c (x,z) y)
        (latticeLocalEquiv c i y) := by
  refine (latticeSignedCoeff_cast (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w)) (latticeSignBits c seq w) x z i).trans ?_
  simp only [latticeLocalCoeff, localGate, Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (congrArg₂ (· * ·) ?_ ?_) ?_) ?_)
  · unfold latticeFreeProduct
    iterate 4
      conv_rhs => rw [Finset.prod_comm]
      refine' Finset.prod_congr rfl (fun _ _ => _)
    erw [prod_atLocation] <;> rfl
  · unfold latticeInputProduct
    iterate 4
      conv_rhs => rw [Finset.prod_comm]
      refine' Finset.prod_congr rfl (fun _ _ => _)
    erw [prod_atLocation, latticeLocalOutputs_other] <;> rfl
  · unfold latticeIndependentChecks
    iterate 3
      conv_rhs => rw [Finset.prod_comm]
      refine' Finset.prod_congr rfl (fun _ _ => _)
    erw [prod_atLocation] <;> rfl
  · unfold latticeOutputProduct
    iterate 3
      conv_rhs => rw [Finset.prod_comm]
      refine' Finset.prod_congr rfl (fun _ _ => _)
    erw [prod_atLocation, latticeLocalOutputs_star] <;> rfl
  · conv_rhs => rw [Finset.prod_comm]
    refine' Finset.prod_congr rfl (fun _ _ => _)
    erw [prod_atLocation] <;> rfl

end
end Q484.Tensor




