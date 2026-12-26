module

public import FourTermBound.DVDSOriginal
public import FourTermBound.DVReadContinuous

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory DT CX
attribute [local irreducible] K E B P T rank
namespace DS

variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

lemma joined_cont {X : Type} [TopologicalSpace X] {a b : ℕ} {f : X → Vec a} {g : X → Vec b}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => Fin.append (f x) (g x) := by
  apply continuous_pi
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    exact (continuous_apply i).comp hf
  | right i =>
    simp only [Fin.append_right]
    exact (continuous_apply i).comp hg

lemma Factor.cont {a : ℕ} (F : Factor a m k) : Continuous F.eval := by
  unfold Factor.eval values Form.eval
  fun_prop

lemma Factors.cont (G : Factors O) (M : Modular O) (i : Pt I.n)
    (r : Pt M.D.m) (u : Pt S.s) (v : Pt S.n) {z : Vec 32 → Vec I.n}
    (hz : Continuous z) :
    Continuous (fun t : Vec 32 × Vec (rest p O.a) => G.read M i (z t.1) t.1 t.2 r u v) := by
  let T := Vec 32 × Vec (rest p O.a)
  have he : Continuous (fun t : T => G.value (z t.1) t.1 t.2 u v) :=
    G.left.cont.comp (joined_cont continuous_snd
      (joined_cont (joined_cont (hz.comp continuous_fst) continuous_fst)
        (continuous_const (y:=Return.labels (S:=S) u v))))
  let b := G.middle.eval (Fin.append (asReal i) (Return.labels (S:=S) u v))
  let c := DQ.pair M.q (M.D.horiz r u v) (M.D.central r u v)
  have hb := S.F.G.cont_prod.comp (he.prodMk (continuous_const (y:=b)))
  have hc := S.F.G.cont_prod.comp (hb.prodMk (continuous_const (y:=c)))
  exact S.data.continuous.comp hc

end DS
end FourTerm
