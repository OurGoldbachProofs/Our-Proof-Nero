import SymMidpointCore
import SymMidpointLeftBad
open MeasureTheory Filter Set SymPrime
open scoped Topology
namespace Sym.Midpoint
open Sym.Average

def AverageLaw (P : Measure Ω) : Prop :=
  ∀ {m : ℕ} (theta : Fin m → AddCircle (1:ℝ)) (χ : (Fin m → AddCircle (1:ℝ)) → ℝ),
  Continuous χ → (∀ x, 0 ≤ χ x) → 0 < χ 0 →
  ∃ (K : Type) (_ : AddCommGroup K) (_ : TopologicalSpace K) (_ : IsTopologicalAddGroup K)
    (_ : T2Space K) (_ : CompactSpace K) (_ : SecondCountableTopology K)
    (_ : MeasurableSpace K) (_ : BorelSpace K) (μ : Measure K) (_ : IsProbabilityMeasure μ)
    (_ : μ.IsAddHaarMeasure) (a : K) (z : Ω → K) (ι : K →+ (ℕ → AddCircle (1:ℝ))),
    Continuous ι ∧ Function.Injective ι ∧ MeasurePreserving z P μ ∧
    DenseRange (fun n : ℤ => n • a) ∧
    (∀ n : ℤ, ∀ᵐ x ∂P, z (shift n x) = z x + n • a) ∧ Detect P shift theta χ μ (proj P z)

def HolderLaw : Prop :=
  ∀ {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [T2Space K] [CompactSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsProbabilityMeasure μ]
    [μ.IsAddHaarMeasure] (ι : K →+ (ℕ → AddCircle (1:ℝ))),
    Continuous ι → Function.Injective ι →
    ∀ {α : K}, DenseRange (fun n : ℤ => n • α) → ∀ {S W : Set K} {φ : K → ℝ} {M : ℝ},
    MeasurableSet S → 0 < μ S → Measurable φ → (∀ x ∈ S, |φ x| ≤ M) →
    W ∈ 𝓝 (0:K) → (∀ h ∈ W, ∀ᵐ x ∂μ, x ∈ S → x-h ∈ S → x+h ∈ S →
      φ (x-h) + φ (x+h) ≤ 2 * φ x) →
    ∃ (d L : ℕ) (π : K →+ (Fin d → AddCircle (1:ℝ))) (B : Set K),
      MeasurableSet B ∧ B ⊆ S ∧ 0 < μ B ∧ ∀ x ∈ B, ∀ y ∈ B, ∀ s : ℕ,
        dist (π x) (π y) < ((2:ℝ)⁻¹)^((s+1)*L) → |φ x - φ y| < ((2:ℝ)⁻¹)^s

theorem bounded_piece {P : Measure Ω} {E : Set Ω} {f : Ω → ℝ}
    (hf : Measurable f) (he : MeasurableSet E) (hp : 0 < P E) :
    ∃ (D : Set Ω) (M : ℝ), MeasurableSet D ∧ D ⊆ E ∧ 0 < P D ∧ ∀ x ∈ D, |f x| ≤ M := by
  let D := fun n : ℕ => E ∩ {x | |f x| ≤ (n:ℝ)}
  have pos : ∃ n, 0 < P (D n) := by
    by_contra! no
    have sub : E ⊆ ⋃ n, D n := by
      intro x hx
      obtain ⟨n,hn⟩ := exists_nat_gt |f x|
      exact mem_iUnion.mpr ⟨n,hx,hn.le⟩
    exact hp.ne' (measure_mono_null sub (measure_iUnion_null fun n => nonpos_iff_eq_zero.mp (no n)))
  obtain ⟨n,hn⟩ := pos
  exact ⟨D n,n,he.inter (measurableSet_le hf.abs measurable_const),inter_subset_left,hn,fun _ h => h.2⟩

theorem factor_of_laws (P : Measure Ω) [IsProbabilityMeasure P]
    (inv : ∀ n, MeasurePreserving (shift n) P P)
    (avg : AverageLaw P) (holder : HolderLaw)
    {R : Set ℕ} {σ B a : ℝ} {f : Ω → ℝ} {E : Set Ω}
    (hr : Bohr R) (hf : Measurable f) (he : MeasurableSet E) (hp : 0 < P E)
    (sub : ∀ y ∈ E, bad R σ B y)
    (eq : ∀ᵐ y ∂P, ∀ n : ℤ, σ * (y n - a*n) = f (shift n y) - f y) :
    ∃ (d L : ℕ) (π : Ω → (Fin d → AddCircle (1:ℝ))) (α : Fin d → AddCircle (1:ℝ))
      (A : Set Ω), MeasurableSet A ∧ 0 < P A ∧
      (∀ ω ∈ A, ∀ n : ℕ, π (shift n ω) = π ω + n • α) ∧
      (∀ x ∈ A, ∀ y ∈ A, ∀ s : ℕ, dist (π x) (π y) < ((2:ℝ)⁻¹)^((s+1)*L) →
        |f x - f y| < ((2:ℝ)⁻¹)^s) := by
  obtain ⟨m,theta,U,hu,hz,bohr⟩ := hr
  obtain ⟨χ,hc,hn,ht,out,le⟩ := chooseWeight hu hz
  obtain ⟨K,add,top,grp,t2,comp,count,ms,bor,μ,prob,haar,α,z,ι,cι,iι,mz,dense,orbit,W,hw,test⟩ :=
    avg theta χ hc hn ht
  obtain ⟨D,M,md,de,pd,bd⟩ := bounded_piece hf he hp
  obtain ⟨S,φ,mS,pS,mφ,bφ,mid,lift⟩ :=
    descend hf md pd mz bd hw (fun A B C hA hB hC hD h =>
      test A B C hA hB hC (corrZero_of_harmonic P shift (fun n => (inv n).measurable)
        theta χ hn out le f hA hB hC (hD.trans de) h (harmonic_of_bad bohr sub eq)))
  obtain ⟨d,L,π,B,mB,bs,pB,hold⟩ := holder μ ι cι iι dense mS pS mφ bφ hw mid
  obtain ⟨A,mA,_,pA,liftA⟩ := lift B mB bs pB
  obtain ⟨G,subG,mG,pG⟩ := exists_measurable_superset_of_null (ae_all_iff.mpr orbit)
  refine ⟨d,L,π ∘ z,π α,A \ G,mA.diff mG,by rwa [measure_sdiff_null pG],?_,?_⟩
  · intro x hx n
    have o : ∀ n : ℤ, z (shift n x) = z x + n • α := Classical.byContradiction fun h => hx.2 (subG h)
    simp [Function.comp_apply,o,map_add]
  · intro x hx y hy s h
    rw [(liftA x hx.1).2,(liftA y hy.1).2]
    exact hold _ (liftA x hx.1).1 _ (liftA y hy.1).1 s h

#print axioms factor_of_laws
end Sym.Midpoint
