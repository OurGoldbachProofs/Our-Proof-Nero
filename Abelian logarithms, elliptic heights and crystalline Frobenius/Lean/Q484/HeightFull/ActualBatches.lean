import Q484.HeightFull.MarkProjectSigma
import Q484.HeightFull.StoppedGrids
import Q484.Height.BernardiActualExp
import Q484.Signed.CMPointFree
namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed Q484.Mixed Q484.Crystal Q484.HeightGrid
open scoped Classical
local instance actualPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {I : Type} [LinearOrder I] [Fintype I]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 4096 in
theorem actual_height_from_batches (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point] (hW : W.Δ ≠ 0)
    [∀ q, TopologicalSpace (bernardiFibre W q)] [∀ q, IsTopologicalAddGroup (bernardiFibre W q)]
    [∀ q, CompactSpace (bernardiFibre W q)] [∀ q, T2Space (bernardiFibre W q)]
    [∀ q, TotallyDisconnectedSpace (bernardiFibre W q)]
    (lift : ∀ q : Nat.Primes, ∃ x y z : bernardiFibre W q → ℚ_[q.val],
      ContinuousAt x 0 ∧ ContinuousAt y 0 ∧ ContinuousAt z 0 ∧
      x 0 = 0 ∧ y 0 ≠ 0 ∧ z 0 = 0 ∧
      ∀ᶠ A in 𝓝 0, A ≠ 0 → z A ≠ 0 ∧
        x A = bernardiActualX W q.val A * z A ∧ y A = bernardiActualY W q.val A * z A)
    (e : ℚ_[p.val] → bernardiFibre W p)
    (he : Filter.map e (𝓝 0) = 𝓝 0)
    (ha : ∀ᶠ z : ℚ_[p.val] × ℚ_[p.val] in 𝓝 0, e (z.1+z.2) = e z.1 + e z.2)
    (a : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])))
    (ht : ∀ᶠ z in 𝓝 0, a.t z = bernardiProjectiveT W p.val
      (bernardiActualX W p.val (e z)) (bernardiActualY W p.val (e z)))
    (complexChart : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℂ)))
    (g : PowerSeries ℂ) (cg : constantCoeff g = 1) (dg : constantCoeff (derivative g) = 0)
    (f df : ℂ → ℂ) (hf : ∀ z, SeriesValue z (X*g) (f z))
    (hd : ∀ z, SeriesValue z (derivative (X*g)) (df z))
    (curv : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ u : ℂ,
      SeriesValue z (derivative (derivative (X*g))) u ∧
      complexChart.w z*(u*f z-(df z)^2) =
        -(complexChart.t z+(((W.b₂ : ℚ)/12 : ℚ) : ℂ)*complexChart.w z)*(f z)^2)
    (fw : ∀ z v q, BernardiEntireIdentity f df z v q)
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P) :
    ∃ (R : PowerSeries ℚ) (d : SigmaFormalChart (bernardiCurve W) R)
      (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
      (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
      (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val]),
      (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
        q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) ∧
      NormalizedLog p.val (RingHom.id ℚ_[p.val]) l ∧
      let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
      let norm := BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
        (fun B => bernardiSum R₀ (q B)))
      norm h ∧ (∀ h', norm h' → h' = h) ∧
      ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 0 < m → k ∣ m →
      ∀ (s : I → ℚ_[p.val]) (U : Matrix (Fin 2) (Fin 2) ℂ)
        (v : I → ℂ × ℂ) (Z : PairIndex I → ℂ) (ε n : ℤ), n ≠ 0 → U.det ≠ 0 →
      let chi := fun i => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀
        ((m : ℚ_[p.val]) * q (P i))
      let x := bernardiGridFrame l (bernardiSum (R₀ + C ((W.b₂ : ℚ_[p.val])/12))) bernardiX q P m chi s
      StoppedBatches (fun j : PairIndex I => j.val.1) (fun j => j.val.2) ε n U v Z p.val x →
      ∀ {T F : Type} [Field T] [CharZero T] [Field F] [CharZero F]
        [Algebra F T] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F T] (emb : ℚ_[p.val] →ₐ[ℚ] T),
        AlgebraicIndependent F (emb ∘ projectMarks x) ∧
        AlgebraicIndependent F (emb ∘ Sum.elim (fun i => q (P i)) (bernardiGridHeight h P)) := by
  obtain ⟨R,d,q,eq,hq,L,⟨l,hl,rfl⟩,h,hh,uniq⟩ :=
    bernardi_actual_exp W p hW lift e he ha a ht complexChart g cg dg f df hf hd curv fw
  refine ⟨R,d,q,l,h,eq,hl,?_⟩
  intro R₀ norm
  refine ⟨hh,uniq,?_⟩
  obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz,hlift⟩ := lift p
  have origin := bernardi_actual_topology W p.val x y z cx cy cz hx hy hz hlift
  have nz : ∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0), A ≠ 0 → q A ≠ 0 := by
    filter_upwards [eq,(bernardi_actual_log W p.val d origin).2] with A heq hA hn
    rw [heq]
    obtain ⟨b,_,_,hb⟩ := hA hn
    intro hzero
    rw [hzero,BernardiAnalytic.zero_w,zero_mul] at hb
    exact neg_ne_zero.mpr one_ne_zero hb.symm
  obtain ⟨k,hk,indep⟩ := bernardi_project_batch ℚ p.val (bernardiActualPoint W p.val) l hl
    bernardiX h q (bernardiChartMap (algebraMap ℚ ℚ_[p.val]) d)
    (by change algebraMap ℚ ℚ_[p.val] 0 = 0; exact map_zero _)
    (by change algebraMap ℚ ℚ_[p.val] 0 = 0; exact map_zero _) hh hq nz W.b₂ P
    (fun m hm i j => ⟨cm_point_free free i m hm, cm_point_sum_free free i j m hm⟩)
  refine ⟨k,hk,?_⟩
  intro m hm div s U v Z ε n hn hU chi frame data
  intro T F _ _ _ _ _ _ _ emb
  have grid := data.grids hn hU
  have marked := marked_independent_of_grids ℚ U _ grid
  have height := indep m hm div s U grid
  exact ⟨(marked.map' (f := emb) emb.injective).extendScalars F,
    (height.map' (f := emb) emb.injective).extendScalars F⟩

end Q484.Height

