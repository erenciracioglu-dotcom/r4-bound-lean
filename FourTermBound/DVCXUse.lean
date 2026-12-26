module

public import FourTermBound.DVCXList

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

open CX


namespace Listed
variable {R : RealSection O} (L : Listed R M)

lemma enough (call : Call p C δ w t I f U) (hg : GroupSize C t m k) :
    (O.a+L.b)^2 ≤ realPairs p := by
  have hd := O.dims
  have hm : O.a ≤ d := by omega
  have hn := (call.forecast.labels O.a _ _ _ hm S.inputs hg).2.1
  exact (Nat.pow_le_pow_left (Nat.add_le_add_left L.bound _) 2).trans (by omega)

lemma dims (call : Call p C δ w t I f U) (hg : GroupSize C t m k) :
    (O.a:ℝ)+L.b ≤ B p := by
  have hl := L.enough call hg
  have hh : O.a+L.b ≤ (O.a+L.b)^2 := Nat.le_self_pow (by decide) _
  exact le_trans (by exact_mod_cast hh.trans hl) (real_pairs_B call.forecast.large)

include L in
theorem usable (call : Call p C δ w t I f U) (hg : GroupSize C t m k) (hs : Translation) :
    ∃ W : Readout R M, (∀ i j, |W.A i j| ≤ reserveLip p) ∧ W.SmallShifts := by
  have hx := call.forecast.large
  by_cases h0 : O.a = 0
  · let D : Fin L.b → Vec O.a := 0
    refine ⟨L.readout D (fun _ _ => rfl),?_,?_⟩
    · intro i j
      exact (show |(0:ℝ)| ≤ reserveLip p by rw [abs_zero]; exact (exp_pos _).le)
    change ShiftControl R.law R.out (values (correct L.primary L.extra D)) (radius (B p)) (exp (-(B p^80)/3))
    rw [L.out]
    exact empty_shifts h0 (exp_pos _).le
  have ha := Nat.pos_of_ne_zero h0
  have hl : 0 < realPairs p := (by decide : 0 < 6).trans_le call.forecast.realLo
  obtain ⟨D,hD⟩ := L.pairs.adjust (exp_pos _) hl ha (L.enough call hg) L.extra
  have he (i : Fin L.b) (hi : (L.extra i).H = 0) : D i = 0 :=
    hD.affine ((pencil_column _ _ _).trans hi)
  refine ⟨L.readout D he,?_,?_⟩
  · intro i j
    have hh := hD.charge (L.central i) (hessianPrice p) (exp_pos _).le
      (by rw [pencil_column]; exact L.small _) j
    exact hh.trans (adjust_price hx)
  change ShiftControl R.law R.out (values (correct L.primary L.extra D)) (radius (B p)) (exp (-(B p^80)/3))
  rw [L.out,L.uniform]
  exact hs _ hx _ _ _ ha (L.dims call hg) (length_small call S O L.size)
    _ _ (hD.strong.increase (shiftCharge_bound hx))

end Listed
end DT
end FourTerm
