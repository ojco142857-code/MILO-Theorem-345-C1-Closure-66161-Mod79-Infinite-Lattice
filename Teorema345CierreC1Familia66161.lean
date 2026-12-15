import Mathlib.Data.ZMod.Basic

/-!
# Teorema #345 del Índice Maestro de MILO (`c1_79_22`)

Extracto puro del Teorema `#345`, correspondiente a la declaración `c1_79_22` en
`FORMAL_N3/Codigo02_MILO66161_Bloque5_C1Proyecciones_Mod7_79_47_73.lean`
(Sección `Código #2`, línea 201).

Para la familia triprima de dos exponentes variables `L = 5^a · 17^b · 66161` en el
régimen `c = 1` (`SING = ({5}, {17}, {66161})`), certifica incondicionalmente que en el
anillo gaussiano finito `(ℤ/79ℤ)[i]` (`T = (5, 4, 5)`), la celda `(a, b) ≡ (2, 2) (mod (5, 4))`
elimina las `20` subclases `(k, l) ∈ Fin 5 × Fin 4` frente a los `48` patrones admisibles
(`c1Mod79Cell 2 2 = true`, es decir, `0` supervivientes en toda la celda).

- Cero `sorry`, cero `sorryAx`, sin `native_decide`; solo axiomas estándar.
-/

namespace MILO.CierreFamilia_5a_17b_66161.Bloque5

abbrev G (R : Type*) := R × R

def gm {R : Type*} [CommRing R] (z w : G R) : G R :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def gc {R : Type*} [CommRing R] (z : G R) : G R := (z.1, -z.2)

def gp {R : Type*} [CommRing R] (z : G R) : Nat → G R
  | 0 => (1, 0)
  | n + 1 => gm (gp z n) z

def orient {R : Type*} [CommRing R] (z : G R) (b : Bool) : G R :=
  if b then gc z else z

def inList {R : Type*} [DecidableEq R] (x : R) (xs : List R) : Bool :=
  xs.any fun y => decide (x = y)

def dedupList {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedupList xs else x :: dedupList xs

def h5_79 : G (ZMod 79) := (25, 18)
def h17_79 : G (ZMod 79) := (35, 44)
def hr_79 : G (ZMod 79) := (15, 48)

abbrev Pat := Nat × Nat × Nat × Nat

def c1Pats : List Pat :=
  ([0, 1, 2, 3] : List Nat).flatMap fun i =>
    [(4, i, 5, 6), (4, i, 6, 5), (i, 4, 5, 6), (i, 4, 6, 5),
     (4, 5, i, 6), (4, 5, 6, i), (5, 4, i, 6), (5, 4, 6, i),
     (4, 6, i, 5), (4, 6, 5, i), (6, 4, i, 5), (6, 4, 5, i)]

def copVals {R : Type*} [CommRing R] (h5 h17 hr : G R) (a b : Nat) : List (List R) :=
  ([false, true] : List Bool).flatMap fun e =>
    ([false, true] : List Bool).map fun f =>
      let z := gm (gm (gp h5 a) (orient (gp h17 b) e)) (orient hr f)
      [z.2, -z.2]

def tabVals {R : Type*} [CommRing R] (h5 h17 hr : G R) (a b c : Nat) : List R :=
  ([false, true] : List Bool).flatMap fun e =>
    ([false, true] : List Bool).flatMap fun f =>
      ([false, true] : List Bool).map fun g =>
        (gm (gm (orient (gp h5 a) e) (orient (gp h17 b) f)) (orient (gp hr c) g)).2

def geomOK {R : Type*} [CommRing R] [DecidableEq R]
    (vs : List (List R)) (pats : List Pat) : Bool :=
  pats.any fun (i, j, k, l) =>
    let ms := (vs[i]?).getD []
    let ns := (vs[j]?).getD []
    let ds := (vs[k]?).getD []
    let ss := (vs[l]?).getD []
    ms.any fun x => ns.any fun y => inList (y - x) ds && inList (y + x) ss

def c1Hit {R : Type*} [CommRing R] [DecidableEq R]
    (h5 h17 hr : G R) (A B : Nat) (a b k l : Nat) : Bool :=
  let vs := copVals h5 h17 hr a b ++
    [tabVals h5 h17 hr ((a + A - k) % A) b 1,
     tabVals h5 h17 hr a ((b + B - l) % B) 1,
     tabVals h5 h17 hr a b 0]
  geomOK vs c1Pats

def c1HitFast {R : Type*} [CommRing R] [DecidableEq R]
    (h5 h17 hr : G R) (A B : Nat) (a b k l : Nat) : Bool :=
  let vs := copVals h5 h17 hr a b ++
    [tabVals h5 h17 hr ((a + A - k) % A) b 1,
     tabVals h5 h17 hr a ((b + B - l) % B) 1,
     tabVals h5 h17 hr a b 0]
  geomOK (vs.map dedupList) c1Pats

def allowedC1Mod79 (a b k l : Nat) : Bool :=
  (b == 0) && (l == 0) &&
  (((a == 0) && ((k == 0) || (k == 1) || (k == 4))) ||
   ((a == 1) && ((k == 3) || (k == 4))) ||
   ((a == 4) && ((k == 1) || (k == 2))))

def c1Mod79Cell (a b : Nat) : Bool :=
  ([0, 1, 2, 3, 4] : List Nat).all fun k =>
    ([0, 1, 2, 3] : List Nat).all fun l =>
      c1HitFast h5_79 h17_79 hr_79 5 4 a b k l == allowedC1Mod79 a b k l

/-- **Teorema `#345` del Índice Maestro de MILO** (`c1_79_22`).
En `(ℤ/79ℤ)[i]`, la celda `(a, b) = (2, 2)` de la familia `L = 5^a · 17^b · 66161`
en régimen `c = 1` coincide exactamente con `allowedC1Mod79 2 2 k l = false` para
las `20` subclases `(k, l) ∈ Fin 5 × Fin 4` (`0` supervivientes). -/
theorem c1_79_22 : c1Mod79Cell 2 2 = true := by decide

#print axioms c1_79_22

end MILO.CierreFamilia_5a_17b_66161.Bloque5
