import Q484.Smooth.SliceDimension
import Q484.Smooth.Bits

namespace Q484.Smooth

noncomputable def gridEmbed (N s m H : ℕ) :
    sliceEndpoint H m N s ↪ (Fin H × (Fin m → Fin N)) where
  toFun p := (p.1.1, fun a => dyadicEmbedding N s
    ((retainedBitEquiv s).symm (fun b => p.2 (finProdFinEquiv (a,b))), p.1.2 a))
  inj' := by
    intro p q h
    have hc (a : Fin m) :
        ((retainedBitEquiv s).symm (fun b => p.2 (finProdFinEquiv (a,b))), p.1.2 a) =
        ((retainedBitEquiv s).symm (fun b => q.2 (finProdFinEquiv (a,b))), q.1.2 a) := by
      apply (dyadicEmbedding N s).injective
      exact congrFun (congrArg Prod.snd h) a
    apply Prod.ext
    · apply Prod.ext
      · exact congrArg (fun z : Fin H × (Fin m → Fin N) => z.1) h
      · funext a
        exact congrArg Prod.snd (hc a)
    · funext j
      obtain ⟨⟨a,b⟩, rfl⟩ := finProdFinEquiv.surjective j
      exact congrFun ((retainedBitEquiv s).symm.injective (congrArg Prod.fst (hc a))) b

end Q484.Smooth

