import Q484.JointCrystal.MarkStable
import Q484.JointCrystal.MarkStableEquations
import Q484.JointCrystal.Reduction
import Q484.Height.MovementBits

namespace Q484.JointCrystal
open Q484.Stopping Q484.Height Q484.Crystal Q484.Readout
variable {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]

noncomputable def integralMarkTensor (i j : J → I) (e : ℤ) (k : ℕ)
    (b : MarkIndex I J → ℤ) : Matrix (MarkWord I J k) (MarkWord I J k) ℤ :=
  Matrix.of fun a y => ∏ t, markIntegerAct i j e 1 b (Pi.single (y t) 1) (a t)

theorem integralMarkTensor_map (i j : J → I) (e : ℤ) (k : ℕ) (b : MarkIndex I J → ℤ)
    (K : Type) [Field K] :
    (integralMarkTensor i j e k b).map (Int.castRingHom K) =
      Matrix.of fun a y : MarkWord I J k => ∏ t, markFieldMatrix i j (e : K) 1
        (fun l => ((b (.inl (l,0)) : K), (b (.inl (l,1)) : K)))
        (fun l => (b (.inr l) : K)) (a t) (y t) := by
  have h := markFieldMatrix_integer K i j e 1 (by simp) b
  simp only [Int.cast_one, one_smul] at h
  ext a y
  rw [Matrix.map_apply, integralMarkTensor, Matrix.of_apply, map_prod, Matrix.of_apply]
  exact Finset.prod_congr rfl fun t _ =>
    congrArg (fun M : Matrix (Col I J) (Col I J) K => M (a t) (y t)) h

theorem marksStable_of_primes [Finite I] [Finite J] (i j : J → I) (e : ℤ) (k : ℕ) :
    ∃ q : ℕ, ∀ (F : Set (MarkWord I J k → ℤ)) (l : ℕ)
      (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
      (∀ f ∈ F, ∀ a, (f a).natAbs ≤ 2^l) →
      q + l * (Fintype.card (MarkWord I J k) + 1) < S.card →
      (∀ p ∈ S, ∀ [Fact p.Prime], ∀ (u : I → ZMod p × ZMod p) (c : J → ZMod p),
        ∀ x ∈ equationSpace (ZMod p) F,
          modTensor p (markFieldMatrix i j (e : ZMod p) 1 u c) x ∈ equationSpace (ZMod p) F) →
      marksStable i j (e : ℂ) (equationSpace ℂ F) := by
  classical
  obtain ⟨s, test⟩ := finite_mark_tests i j (e : ℂ) k
  let size := fun b a y => (integralMarkTensor i j e k b a y).natAbs
  let M := s.sup (fun b => Finset.univ.sup (fun a => Finset.univ.sup (size b a)))
  obtain ⟨q, hq⟩ := movement_bits (Fintype.card (MarkWord I J k)) M
  refine ⟨q, ?_⟩
  intro F l S hp height many stable
  apply test
  intro b hb x hx
  have hM (a y) : |integralMarkTensor i j e k b a y| ≤ (M : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr ((Finset.le_sup (f := size b a) (Finset.mem_univ y)).trans
      ((Finset.le_sup (f := fun r => Finset.univ.sup (size b r)) (Finset.mem_univ a)).trans
        (Finset.le_sup (f := fun t => Finset.univ.sup (fun r => Finset.univ.sup (size t r))) hb)))
  have h := stable_equations (integralMarkTensor i j e k b) F _ M _ height hM
    (hq l) S hp many (by
      intro p hps inst y hy
      rw [integralMarkTensor_map]
      exact stable p hps (fun r => ((b (.inl (r,0)) : ZMod p), (b (.inl (r,1)) : ZMod p)))
        (fun r => (b (.inr r) : ZMod p)) y hy) x hx
  simp only [integralMarkTensor_map, markFieldMatrix_complex] at h
  exact h

end Q484.JointCrystal

