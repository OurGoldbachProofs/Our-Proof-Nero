import Q484.PositiveSection.ZeroOtherInflate
import Q484.PositiveSection.ZeroDeriv

namespace Q484.PositiveSection
open Q484.Readout MvPolynomial
set_option maxHeartbeats 2300000

theorem zeroOtherCoordJet {n l : ℕ} {K F R ρ I : Type} [Field K] [Field F]
    [Algebra K F] [CommRing R] [Algebra K R] [Fintype ρ] [Fintype I]
    (e : Fin n ↪ Fin l) (b : ρ → I) (W : Fin l → I → MvPolynomial I F)
    (z : I → F) (x : ρ → R) (D : Fin n → Derivation K R R)
    (P : Fin n → ρ → MvPolynomial ρ K) (ev : R →+* F)
    (he : ∀ a, ev (algebraMap K R a) = algebraMap K F a)
    (hp : ∀ i j, aeval x (P i j) = D i (x j))
    (hz : ∀ j, z (b j) = ev (x j))
    (hon : ∀ i j, W (e i) (b j) = MvPolynomial.map (algebraMap K F) (rename b (P i j)))
    (hoff : ∀ i ∉ Set.range e, ∀ j, W i (b j) = 0) (j : ρ) :
    algebraicJet (fun t => zeroWordD W t) (aeval z) (X (b j)) =
      inflateJet e (algebraicJet (fun i => D i) ev (x j)) := by
  classical
  let φ : MvPolynomial ρ K →+* MvPolynomial I F :=
    (MvPolynomial.map (algebraMap K F)).comp (rename b).toRingHom
  have hX (a : ρ) : φ (X a) = X (b a) := by simp [φ]
  have hC (a : K) : φ (C a) = C (algebraMap K F a) := by simp [φ]
  have hd {T B : Type} [Field B] [Fintype T] (V : Fin l → T → MvPolynomial T B)
      (i : Fin l) (a : T) : zeroWordD V i (X a) = V i a := by
    rw [zeroWordD_apply, Finset.sum_eq_single a, pderiv_X_self, mul_one]
    · intro c _ hc
      rw [pderiv_X_of_ne (Ne.symm hc),mul_zero]
    · simp
  have hd' (i : Fin n) (a : ρ) : zeroWordD P i (X a) = P i a := by
    rw [zeroWordD_apply, Finset.sum_eq_single a, pderiv_X_self, mul_one]
    · intro c _ hc
      rw [pderiv_X_of_ne (Ne.symm hc),mul_zero]
    · simp
  have hcomm (i : Fin n) (p : MvPolynomial ρ K) :
      zeroWordD W (e i) (φ p) = φ (zeroWordD P i p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [hC,zeroWordD_apply]
    | add p q h₁ h₂ => simp only [map_add,h₁,h₂]
    | mul_X p a ih =>
      simp only [map_mul,Derivation.leibniz,smul_eq_mul,hX,hd,hd',ih,map_add,hon]
      rfl
  have hout (i : Fin l) (hi : i ∉ Set.range e) (p : MvPolynomial ρ K) :
      zeroWordD W i (φ p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [hC,zeroWordD_apply]
    | add p q h₁ h₂ => simp [h₁,h₂]
    | mul_X p a ih => simp [Derivation.leibniz,hX,hd,hoff i hi,ih]
  have hval (p : MvPolynomial ρ K) : aeval z (φ p) = ev (aeval x p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [hC,he]
    | add p q h₁ h₂ => simp only [map_add,h₁,h₂]
    | mul_X p a ih => simp only [map_mul,hX,aeval_X,ih,hz]
  rw [← hX,zeroOtherInflate e (fun i => zeroWordD P i) (fun i => zeroWordD W i)
    φ (aeval z) (X j) (map_zero _) (fun i => map_zero (zeroWordD W i)) hcomm hout]
  congr 1
  funext k
  unfold algebraicJet
  congr 1
  funext u
  rw [Function.comp_apply,hval]
  have hw := flowLift_word x D P (fun i a => (hp i a).symm) u (X j)
  rw [aeval_X] at hw
  rw [hw]
  rfl

end Q484.PositiveSection
