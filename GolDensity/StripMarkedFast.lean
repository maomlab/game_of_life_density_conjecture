import GolDensity.StripMarkedCheck

/-!
# The packed marked certificate (2026-12-27, ROADMAP P.4)

The numbered certificate `MNum` read from records, and tests in raw natural-number operations that the kernel evaluates fast.

* State record `S k`: bits `0..23` the state upside down, `24..31` the kind, `32..63` the last three letters; then entries of 64 bits: the
  target (24 bits) and phi with `2^39` added (40 bits).  The entry of the letter `g` is at `slot κ g`.
* Vertex record `V i`: upper state (24), lower state (24), potential with `2^47` added (48), number of the first step (40), number of letters (16).
* Step record `E o`, `o` from the vertex: fields of 40 bits, the letter `c + 64 m` (12) and the target vertex (28).  The letters of the vertex
  come first, then the targets of its silent steps (four places).
* Window record `B (4096 a + 64 b + c)`: 512 fields of 48 bits, for the marks `m0 + 8 m1 + 64 m2` of the three columns, with what is paid there
  (excess, block term and tie together, `2^47` added); then 64 fields of 28 bits, the vertices after these three columns with the marks `m0, m1`.
* `T w`: the tie.  `W`, `X`: the windows as masks of 64 bits, and the masks of the letters that such a window lets through.

What costs time in the kernel (2026-12-27): an operation on natural numbers well below 1 microsecond, a step of a recursor 2 to 6, a level of a
tree 13, a step of a function on lists 100 and more; `+` and `*` through their type classes with a loop variable are worse still.  So the tests use
`Nat.add`, …, loops made of `Nat.rec` (`allB`, `orB`) and small tables in literals.
-/

open Finset

namespace StripRegular

structure MPack where
  K : ℕ
  D : ℕ
  eta : ℕ
  nv : ℕ
  S : ℕ → ℕ
  V : ℕ → ℕ
  E : ℕ → ℕ
  W : ℕ
  X : ℕ
  B : ℕ → ℕ
  T : ℕ → ℕ

/-! ### Loops -/

/-- `f k` for all `k < n`. -/
noncomputable def allB (f : ℕ → Bool) (n : ℕ) : Bool := Nat.rec (motive := fun _ => Bool) true (fun k ih => Bool.rec (motive := fun _ => Bool) false ih (f k)) n

/-- `f (lo + k)` for all `k < n`. -/
noncomputable def allF (f : ℕ → Bool) (lo n : ℕ) : Bool := allB (fun k => f (Nat.add lo k)) n

/-- The numbers `f k`, `k < n`, joined as masks. -/
noncomputable def orB (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.lor (f k) acc) n

/-- `x` if `b`, else `y`. -/
noncomputable def selN (b : Bool) (x y : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) y x b
noncomputable def selB (b : Bool) (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y x b

theorem allB_iff {f : ℕ → Bool} {n : ℕ} : allB f n = true ↔ ∀ k < n, f k = true := by
  induction n with
  | zero => exact ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => rfl⟩
  | succ n ih =>
    have e : allB f (n + 1) = Bool.rec (motive := fun _ => Bool) false (allB f n) (f n) := rfl
    rw [e]
    constructor
    · intro h k hk
      cases hn : f n with
      | false => rw [hn] at h; exact absurd (show false = true from h) (by decide)
      | true =>
        rw [hn] at h
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | rfl
        · exact ih.mp h k h'
        · exact hn
    · intro h
      rw [h n (Nat.lt_succ_self n)]
      exact ih.mpr fun k hk => h k (Nat.lt_succ_of_lt hk)

theorem upTo_allF {f : ℕ → Bool} {a : ℕ} (h : TabCert2.UpTo f a) {n : ℕ} (hb : allF f a n = true) : TabCert2.UpTo f (a + n) := by
  intro i hi
  by_cases hia : i < a
  · exact h i hia
  · have := allB_iff.mp hb (i - a) (by omega)
    have e : Nat.add a (i - a) = i := by show a + (i - a) = i; omega
    rwa [e] at this

theorem testBit_orB (f : ℕ → ℕ) (n x : ℕ) : (orB f n).testBit x = true ↔ ∃ k < n, (f k).testBit x = true := by
  induction n with
  | zero => simp [orB]
  | succ n ih =>
    have e : orB f (n + 1) = f n ||| orB f n := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact ⟨n, Nat.lt_succ_self n, h⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, h⟩
    · rintro ⟨k, hk, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | rfl
      · exact Or.inr ⟨k, h', h⟩
      · exact Or.inl h

theorem testBit_foldr_lor (f : ℕ → ℕ) (l : List ℕ) (x : ℕ) : (l.foldr (fun k acc => Nat.lor (f k) acc) 0).testBit x = true ↔ ∃ k ∈ l, (f k).testBit x = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    show ((f a) ||| (l.foldr (fun k acc => Nat.lor (f k) acc) 0)).testBit x = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp

theorem orB_eq (f : ℕ → ℕ) (n : ℕ) : orB f n = (List.range n).foldr (fun k acc => Nat.lor (f k) acc) 0 := by
  apply Nat.eq_of_testBit_eq
  intro x
  rw [Bool.eq_iff_iff, testBit_orB, testBit_foldr_lor]
  simp only [List.mem_range]

theorem selN_eq (b : Bool) (x y : ℕ) : selN b x y = if b = true then x else y := by cases b <;> rfl
theorem selB_eq (b : Bool) (x y : Bool) : selB b x y = if b = true then x else y := by cases b <;> rfl

namespace MPack

/-- `w` bits of `x` from the bit `s`. -/
def fd (x s w : ℕ) : ℕ := Nat.mod (Nat.shiftRight x s) (Nat.pow 2 w)

theorem fd_lt (x s w : ℕ) : fd x s w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)

/-- The place of the entry of the letter `g` at a state of kind `κ`. -/
def slot (κ g : ℕ) : ℕ := if κ = 2 then (if g = 51 then 0 else 1) else if κ = 3 ∧ g = 48 then 16 else g

def ud (s : ℕ) : ℕ := fd s 0 24
def kd (s : ℕ) : ℕ := fd s 24 8
def la (s : ℕ) : ℕ := fd s 32 32
/-- The entry at a place of a state record. -/
def en (s p : ℕ) : ℕ := Nat.shiftRight s (Nat.add 64 (Nat.mul 64 p))
def tg (e : ℕ) : ℕ := Nat.mod e 16777216
def ph (e : ℕ) : ℕ := fd e 24 40

/-- The letter and the target of the step `t` of a step record. -/
def ex (r t : ℕ) : ℕ := fd r (Nat.mul 40 t) 12
def ej (r t : ℕ) : ℕ := fd r (Nat.add (Nat.mul 40 t) 12) 28

/-- Marks from a window and the window of the next pair of generations. -/
def mkOf (c c' : ℕ) : ℕ := Nat.xor (c % 8) (c' / 8)

def ix (w : ℕ × ℕ × ℕ) : ℕ := Nat.add (Nat.add (Nat.mul 4096 w.1) (Nat.mul 64 w.2.1)) w.2.2

/-- What is paid at a window with the marks `m`, `2^47` added. -/
def pay (b m : ℕ) : ℕ := fd b (Nat.mul 48 m) 48

/-- One bit. -/
def tb (a n : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight a n) 2) 1

theorem tb_eq (a n : ℕ) : tb a n = a.testBit n := by
  rw [Bool.eq_iff_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, tb, Nat.beq_eq]
  show (a >>> n) % 2 = 1 ↔ _
  rw [Nat.shiftRight_eq_div_pow]

variable (P : MPack)

def wm (a b : ℕ) : ℕ := fd P.W (Nat.mul 64 (Nat.add (Nat.mul 64 a) b)) 64
def nx (a b : ℕ) : ℕ := fd P.X (Nat.mul 64 (Nat.add (Nat.mul 64 a) b)) 64

/-- The numbered certificate that the records hold. -/
def num : MNum where
  K := P.K
  D := P.D
  eta := P.eta
  tab := fun k g => if MNum.allow (kd (P.S k)) g = 0 then 0 else tg (en (P.S k) (slot (kd (P.S k)) g)) + 1
  kind := fun k => kd (P.S k)
  last := fun k => la (P.S k)
  ud := fun k => ud (P.S k)
  phi := fun k g => if MNum.allow (kd (P.S k)) g = 0 then 0 else (ph (en (P.S k) (slot (kd (P.S k)) g)) : ℤ) - 549755813888
  blk := fun w w' => (pay (P.B (ix w)) (mkOf w.1 w'.1 + 8 * mkOf w.2.1 w'.2.1 + 64 * mkOf w.2.2 w'.2.2) : ℤ) - 140737488355328 -
    P.D * MNum.chiN w.2.1 - P.T (ix w) + P.T (ix w')
  tie := fun w => P.T (ix w)
  wm := P.wm
  nv := P.nv
  vt := fun i => fd (P.V i) 0 24
  vb := fun i => fd (P.V i) 24 24
  hv := fun i => (fd (P.V i) 48 48 : ℤ) - 140737488355328
  sil := fun i s => ej (P.E (fd (P.V i) 96 40)) (Nat.add (fd (P.V i) 136 16) s)
  succ := fun i => (List.range (fd (P.V i) 136 16)).map fun t => (ex (P.E (fd (P.V i) 96 40)) t, ej (P.E (fd (P.V i) 96 40)) t)

/-! ### The test of a state -/

/-- `allow κ g` and `udN g` from tables of bytes. -/
def alT : ℕ := 578213416234087940416990231168512465850638196087426839867276500375161693143952112483084293697725142000404180140932543843634074450987294442736990472891726977884803837220411940620920931729920645285046010746926439613834792557029066249954350892965086973483791926545981458726468859708184447487562324072188569749928872699645243834281703050319999351864416809399106358445820752454687794076655880153986759583469526499346246785108569578981590300491725295511241922394066461389290253786870435595677370951165084727310315094133467169812616474308306153668813684586946443939721075315113262837947974810410665014541089962248744535965901501155642933746647727427902663683990416052439203946772347407842112966427532390133804381367294714681601877384518069546659697358651370978844742093647295502551300142443764717861102792825177349
def udTab : ℕ := 3312107270823041538569867112041944922696063951004162523464097555808462915955347094789281639651453051822788614465855160576573504298805852121308097620804096
def al (κ g : ℕ) : ℕ := fd alT (Nat.mul 8 (Nat.add (Nat.mul 64 κ) g)) 8
def un (g : ℕ) : ℕ := fd udTab (Nat.mul 8 g) 8

theorem al_eq : ∀ κ < 6, ∀ g < 64, al κ g = MNum.allow κ g := by decide +kernel
theorem un_eq : ∀ g < 64, un g = udN g := by decide +kernel

/-- `slot`, for the kernel. -/
noncomputable def sl (κ g : ℕ) : ℕ := selN (Nat.beq κ 2) (selN (Nat.beq g 51) 0 1) (selN (Nat.beq κ 3) (selN (Nat.beq g 48) 16 g) g)

theorem sl_eq (κ g : ℕ) : sl κ g = slot κ g := by
  unfold sl slot
  simp only [selN_eq, Nat.beq_eq]
  by_cases h2 : κ = 2
  · simp [h2]
  · by_cases h3 : κ = 3 <;> by_cases h4 : g = 48 <;> simp [h2, h3, h4]

/-- One entry that the kind allows (`a`): the target (its record is `st`), its kind, its letters, its flip, and phi of the flip. -/
noncomputable def fEnt1 (st e e' a l pl g : ℕ) : Bool :=
  Nat.blt (tg e) P.K && tb a (kd st) && selB (Nat.ble 64 a) (Nat.beq (la st) l) (Nat.beq (la st) (Nat.add g pl)) && Nat.beq (tg e') (ud st) &&
    Nat.beq (Nat.add (ph e) (ph e')) 1099511627776

noncomputable def fEnt (s su κ l pl g : ℕ) : Bool :=
  selB (Nat.beq (al κ g) 0) true (P.fEnt1 (P.S (tg (en s (sl κ g)))) (en s (sl κ g)) (en su (sl κ (un g))) (al κ g) l pl g)

/-- The state `k` with its record `s` and the record `su` of the state upside down. -/
noncomputable def fSt1 (k s su : ℕ) : Bool :=
  Nat.blt (ud s) P.K && Nat.beq (ud su) k && Nat.beq (kd su) (kd s) && Nat.beq (la su) (MNum.udLast (la s)) && Nat.blt (kd s) 6 &&
    allB (P.fEnt s su (kd s) (la s) (Nat.add (Nat.mul 64 (Nat.mod (la s) 64)) (Nat.mul 4096 (Nat.mod (Nat.div (la s) 64) 16)))) 64

noncomputable def fSt (k : ℕ) : Bool := P.fSt1 k (P.S k) (P.S (ud (P.S k)))

/-- The entry of the letter `g` of the state `k`. -/
def ent (k g : ℕ) : ℕ := en (P.S k) (slot (kd (P.S k)) g)

theorem tab_some {k g : ℕ} (h : MNum.allow (kd (P.S k)) g ≠ 0) : P.num.tab k g = tg (P.ent k g) + 1 := ite_eq_right h
theorem tab_none {k g : ℕ} (h : MNum.allow (kd (P.S k)) g = 0) : P.num.tab k g = 0 := ite_eq_left h
theorem phi_some {k g : ℕ} (h : MNum.allow (kd (P.S k)) g ≠ 0) : P.num.phi k g = (ph (P.ent k g) : ℤ) - 549755813888 := ite_eq_right h
theorem phi_none {k g : ℕ} (h : MNum.allow (kd (P.S k)) g = 0) : P.num.phi k g = 0 := ite_eq_left h
theorem kind_num (k : ℕ) : P.num.kind k = kd (P.S k) := rfl
theorem last_num (k : ℕ) : P.num.last k = la (P.S k) := rfl
theorem ud_num (k : ℕ) : P.num.ud k = ud (P.S k) := rfl

theorem state_of_fast {k : ℕ} (h : P.fSt k = true) : P.num.stateOK k = true := by
  unfold fSt fSt1 at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have h6 := allB_iff.mp h6
  unfold MNum.stateOK
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, fun g hg => ?_⟩
  have hud := MNum.allow_ud _ h5 g hg
  unfold MNum.entryOK MNum.flipOK
  rw [ud_num]
  by_cases ha : MNum.allow (kd (P.S k)) g = 0
  · have ha' : MNum.allow (kd (P.S (ud (P.S k)))) (udN g) = 0 := by rw [h3, hud, ha]
    rw [kind_num, ite_eq_left ha, P.tab_none ha, P.tab_none ha', P.phi_none ha, P.phi_none ha', ite_eq_left rfl]
    exact ⟨rfl, rfl⟩
  · have ha' : MNum.allow (kd (P.S (ud (P.S k)))) (udN g) ≠ 0 := by rw [h3, hud]; exact ha
    have := h6 g hg
    unfold fEnt at this
    rw [al_eq _ h5 _ hg, un_eq _ hg, sl_eq, sl_eq, selB_eq, ite_eq_right (fun h0 => ha (Nat.beq_eq.mp h0))] at this
    unfold fEnt1 at this
    rw [selB_eq, tb_eq] at this
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at this
    obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := this
    have x4 : tg (P.ent (ud (P.S k)) (udN g)) = ud (P.S (tg (P.ent k g))) := by unfold ent; rw [h3]; exact e4
    have x5 : ph (P.ent k g) + ph (P.ent (ud (P.S k)) (udN g)) = 1099511627776 := by unfold ent; rw [h3]; exact e5
    rw [kind_num, ite_eq_right ha, P.tab_some ha, P.tab_some ha', P.phi_some ha, P.phi_some ha', ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
      kind_num, last_num, last_num, ud_num, x4]
    refine ⟨?_, ?_⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨⟨Nat.succ_pos _, e1⟩, e2⟩, ?_⟩
      by_cases h64 : 64 ≤ MNum.allow (kd (P.S k)) g
      · rw [ite_eq_left (Nat.ble_eq.mpr h64), Nat.beq_eq] at e3
        rw [ite_eq_left h64]; exact e3
      · rw [ite_eq_right (fun h' => h64 (Nat.ble_eq.mp h')), Nat.beq_eq] at e3
        rw [ite_eq_right h64]
        refine e3.trans ?_
        show g + (64 * (la (P.S k) % 64) + 4096 * (la (P.S k) / 64 % 16)) = g + 64 * (la (P.S k) % 64) + 4096 * (la (P.S k) / 64 % 16)
        ring
    · simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨trivial, by omega⟩

/-! ### The test of a vertex -/

def rjc (e e' : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mod e 4) (Nat.mul 4 (Nat.mod e' 2))) (Nat.mul 8 (Nat.mod (Nat.div e 4) 4))) (Nat.mul 32 (Nat.mod (Nat.div e' 4) 2))
def rjm (e e' : ℕ) : ℕ := Nat.add (Nat.mod (Nat.div e 16) 4) (Nat.mul 4 (Nat.mod (Nat.div e' 16) 2))
def rup (c m : ℕ) : ℕ := Nat.add (Nat.div c 8) (Nat.mul 8 (Nat.xor (Nat.mod c 8) m))

/-- The letters that the windows allow: `w0`, `w1` the masks of the windows `(z0, z1)`, `(c1, c2)`. -/
noncomputable def fAllowed1 (w0 w1 c2 z1 : ℕ) : ℕ :=
  orB (fun m => selN (tb w0 (rup c2 m)) (Nat.shiftLeft (Nat.land w1 (P.nx z1 (rup c2 m))) (Nat.mul 64 m)) 0) 8

noncomputable def fAllowed (c1 c2 z0 z1 : ℕ) : ℕ := P.fAllowed1 (P.wm z0 z1) (P.wm c1 c2) c2 z1

/-- The letters that a state reads, as the upper and as the lower state. -/
def rdT (κ : ℕ) : ℕ := fd 925523631809047918457636178398472149530979529291862457105808750992917071355413037465274014056775024184693717184535545812055739170421894179105260760891579084180920116545875345618513412833820125597403373407019299114527934287797620044551996530773468972247132669948977606457664702267116911262427748964842351987457240862992021295750643182110911703641080285468446945901484879498272630278745576830838913404511599946839727748291692137956582565216738913612425743449297316689531032092032370856614062858788278217646543143220933165720684730951745493294074356036409973197172623318134806517179512083718521725352560076564080982507647817730501447451875076843303706936897990586938632337791013511421433700285898606126469112090456285169286011649781978471710611418651024939636651994069394815018381173337029635500093535882311255757109700519069982299775152210196760705227230633182757912575 (Nat.mul 512 κ) 512
def rdB (κ : ℕ) : ℕ := fd 147444421139692424806332508947970678791912740002293844166155507595666231751707788683186494892919911210103065935937798680126688985001760082897932570587390368363717660747156843678095646406327885709977378857526085593455756966723969876049405502548555925271622299825305633042242159151024247062620888305933442038492579081905909569347023046466936741356658624022276815387265287720480913978116647838999632575068182342360478025134361907450469664265606725087577532639219623827770026111712573316473055512815315057149232086351102801361804378542754439284197614981239594026347039443409043613802816306443640330297986263571329263774217984389416121414004096025450160428150429480586673971713396482331555668445089391353317784483850317059580731437938772086917120453014189137130946713157882440315947025374508625778650896435800702975 (Nat.mul 512 κ) 512

theorem rdT_eq : ∀ κ < 6, rdT κ = MNum.reads MNum.topL κ := by decide +kernel
theorem rdB_eq : ∀ κ < 6, rdB κ = MNum.reads MNum.botL κ := by decide +kernel

/-- The places of the entries of the two row pairs for the letter `c + 64 m`, 16 bits each. -/
def offT : ℕ := 68172782456659003501300089587144592231600710075024620803380968893779454350351758792577387263814183653236368339562670094809384850566208286369336893993533407593013303610701327404223003269823001245461690932001961151198523908025605846831611165193595071394325330688171372004002236370275907127147019309076242607834978833590839586404795491774896922256020536412746383978544807491314459637004324493493136057763692924074383500172051105440447778769989324643629872081755901682862022104030346642618384785174118133292346926029983946607529920931834739680249622019349748336272881664695051098634794070529560099290505004425031927734454336008069211998355328794056587206085134633908459762114099083663241613182508887790333679612195197661105710305965111780267719401201907304161728217862336646663369796117590644934368458671048098165844903607349756100189731240443250345139974820779124063520029315696354013073803182126757876444364805267440053405938771206589757586039569347557683943855358558280059441155448084951135354750682407482524619099701393424831218009665876415678512924702089679061311218191476994428404731299435666795331997802257580766019402363127792969536356711698189741011409018044055894309652747629182612932725715573309326134584057215826265408294421014208068323565293815168320869200473807906908333421731670960695190785464813721019982925675039568213937095065270761165590290309937694021141519831142149622042090213839950194633799174446829731315712569237236031913837337667038253229428648885007899870188236829567417892388044367917366877611255611563796552774216845421213001830143486285961638311020551426180502754101151628983013149556297813267406593630263467183367454293965416698377453122193905671840204364371315157341615650986166639663970505952348611199667451220272167597001364639572443306172034625790667320584544133275210583631191841525988365900150299037567967474304866395849578533639280929497346304189133205566363225580651562638803391640386996716194404114709831089502422049471367169165046274468726321320854975604497347384954961128178848255421425743348704105891183063136840851883950504504160281923640507350087064935112832518509561986195891698339811034400108410013882666414670447499743207725260121450597377381393425377528052901600607860792282390914683543671451272050796152865692782946282719643234114326212543616174700703950811517121376687166542314933636867495954547562517659333748936801570072799775306781822468486252740059429618128202543966791121399996148168669155220386883103024161488960
def offB : ℕ := 68172798710072798039256280108991215267304565890706990108254081605731432387988654307939114586574037618487924478896661242534336721831803952218288367005057702765125150676150242141441191485589971466939078895958840216546134254107139084956252963114277148994287667579234463864129012755861980194341297912439474257555997304115515865271816244254633589283498483208915545578023089551599452209194849840920050187918735317875477807114882167914036177887340643427075629011889360815481624643451118568484842977749562225446287296776495403713723556408695339234297396228809923747013926542684993404426804943083282488801536132995905385642755164254013709862860126509750364670404955975205148149728760979269351142921448803564317491113262509889663534078513278158148707249388036311086463996060443554270601281546834143304086807868684307592920789859849039986405578077007867262281877681554306725205040279248750896626209536370494391138053574894600775645170939783214327008635750943788445982599780972129177036991294865765722865012540310865099572949035574719180798636498617177052803127848364290711197704471044562193137349910773118275029634309096350733517458163627603853159918354928611218674029540775406087185077312690658762857855765330554418427347125313001204662984591452274534146399340076607985392032322489961966775491210635718979810402638158279066342573963718527756019605876452042072877714334657193020112335177626201423715735402720910257358736918275206025087610504526111704248344484368618904291437139955019110525976244387161673150231048035894997741946916373170359297062319291786862476685540851712776424625465036145413441457266363623871964150290208826583360481182202526684681441189715260435251544916335072695734182692661795264218992257830581122238663943732585065360496663297277562529759421236044706872933183918551892596982390872313578384784576550278179293329388885530538685368693996542148123880059989664166737716526997843197093140168837108705352106505222599961657778728506388348554594793140231499465206361364061080196251928209893367099230021213942485125632910423438589629983143234306994679457911548529895643376589707713563881236544749924458725084521961270579281752290759087503527262708638914993216184548970128890948644320773525786860419083486513632167334104725170819148913173860842323880430370024650704637507337631207475508357320515699985209398357944164222149433233592716771625099205970470304225250133324981652059492078030283962133586629252784310457881007450711071622022900360438074889096572243542080

theorem offT_eq : ∀ x < 512, fd offT (Nat.mul 16 x) 16 = Nat.add 64 (Nat.mul 64 (MNum.topL (x % 64) (x / 64))) := by decide +kernel
theorem offB_eq : ∀ x < 512, fd offB (Nat.mul 16 x) 16 = Nat.add 64 (Nat.mul 64 (MNum.botL (x % 64) (x / 64))) := by decide +kernel

/-- The vertex `j`, of which `v` is the record, is the pair `t, u` or `u, t`. -/
noncomputable def fAt1 (v j t u : ℕ) : Bool :=
  Nat.blt j P.nv && selB (Nat.beq (fd v 0 48) (Nat.add t (Nat.mul 16777216 u))) true (Nat.beq (fd v 0 48) (Nat.add u (Nat.mul 16777216 t)))

noncomputable def fAt (j t u : ℕ) : Bool := P.fAt1 (P.V j) j t u

/-- One letter `x` that leads to `j`, with record `v`, by the entries `ea`, `eb`: `pb` the record of the window from the marks of the vertex on,
`R` the potential of the vertex with all offsets. -/
noncomputable def fEdge1 (pb R x j v ea eb : ℕ) : Bool :=
  P.fAt1 v j (tg ea) (tg eb) && Nat.ble (Nat.add (Nat.add (Nat.add (fd pb (Nat.mul 3072 (Nat.div x 64)) 48) (fd v 48 48)) (ph ea)) (ph eb)) R

noncomputable def fEdge (sa sb pb R x j : ℕ) : Bool :=
  P.fEdge1 pb R x j (P.V j) (Nat.shiftRight sa (fd offT (Nat.mul 16 x) 16)) (Nat.shiftRight sb (fd offB (Nat.mul 16 x) 16))

/-- A silent step: the entry `e`, the other state `u`, the potential `h`, the target `j`. -/
noncomputable def fSil1 (e u h j : ℕ) : Bool := P.fAt j (tg e) u && Nat.ble (Nat.add (fd (P.V j) 48 48) (ph e)) (Nat.add h 549755813888)

/-- The silent steps of a state with record `s`; their targets are the fields `n`, `n + 1` of the step record `r`. -/
noncomputable def fSil (s u h r n : ℕ) : Bool :=
  selB (Nat.beq (kd s) 3) (P.fSil1 (en s 16) u h (ej r n))
    (selB (Nat.beq (kd s) 2) (P.fSil1 (en s 0) u h (ej r n) && P.fSil1 (en s 1) u h (ej r (Nat.add n 1))) true)

/-- The letters of a vertex: `sa`, `sb` its states, `h` its potential, `r` its steps, `n` their number, `c0 c1 c2 m0 m1` its columns and marks. -/
noncomputable def fRead1 (sa sb h r n c0 c1 c2 m0 m1 : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.land (P.fAllowed c1 c2 (rup c0 m0) (rup c1 m1)) (rdT (kd sa))) (rdB (kd sb))) (orB (fun t => Nat.pow 2 (ex r t)) n) &&
    allB (fun t => P.fEdge sa sb (Nat.shiftRight (P.B (ix (c0, c1, c2))) (Nat.mul 48 (Nat.add m0 (Nat.mul 8 m1))))
      (Nat.add h (Nat.add 141836999983104 P.eta)) (ex r t) (ej r t)) n

noncomputable def fRead (sa sb l l' h r n : ℕ) : Bool :=
  P.fRead1 sa sb h r n (rjc (Nat.mod (Nat.div l 4096) 64) (Nat.mod (Nat.div l' 4096) 64)) (rjc (Nat.mod (Nat.div l 64) 64) (Nat.mod (Nat.div l' 64) 64))
    (rjc (Nat.mod l 64) (Nat.mod l' 64)) (rjm (Nat.mod (Nat.div l 64) 64) (Nat.mod (Nat.div l' 64) 64)) (rjm (Nat.mod l 64) (Nat.mod l' 64))

/-- The vertex is a pair of states in order, and comes before the next one. -/
noncomputable def fOrd (i a b w : ℕ) : Bool :=
  Nat.ble a b && Nat.blt b P.K && (Nat.ble P.nv (Nat.add i 1) || (Nat.blt a (fd w 0 24) || (Nat.beq a (fd w 0 24) && Nat.blt b (fd w 24 24))))

noncomputable def fVert2 (a b sa sb h r n : ℕ) : Bool :=
  (P.fSil sa b h r n && P.fSil sb a h r (Nat.add n 2)) && P.fRead sa sb (la sa) (la sb) h r n

noncomputable def fVert1 (i v : ℕ) : Bool :=
  P.fOrd i (fd v 0 24) (fd v 24 24) (P.V (Nat.add i 1)) &&
    P.fVert2 (fd v 0 24) (fd v 24 24) (P.S (fd v 0 24)) (P.S (fd v 24 24)) (fd v 48 48) (P.E (fd v 96 40)) (fd v 136 16)

noncomputable def fVert (i : ℕ) : Bool := P.fVert1 i (P.V i)

/-! ### Its soundness -/

variable {P}

theorem tg_lt (e : ℕ) : tg e < 16777216 := Nat.mod_lt _ (by norm_num)

theorem at_of_fast {j t u : ℕ} (ht : t < 16777216) (hu : u < 16777216) (h : P.fAt j t u = true) : P.num.At j t u := by
  unfold fAt fAt1 at h
  rw [selB_eq, Bool.and_eq_true, Nat.blt_eq] at h
  have h : j < P.nv ∧ (fd (P.V j) 0 48 = Nat.add t (Nat.mul 16777216 u) ∨ fd (P.V j) 0 48 = Nat.add u (Nat.mul 16777216 t)) := by
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    split_ifs at h2 with h3
    · exact Or.inl (Nat.beq_eq.mp h3)
    · exact Or.inr (Nat.beq_eq.mp h2)
  obtain ⟨h1, h2⟩ := h
  have e0 : ∀ v : ℕ, fd v 0 48 = v % 281474976710656 := fun v => rfl
  have e1 : ∀ v : ℕ, fd v 0 24 = v % 16777216 := fun v => rfl
  have e2 : ∀ v : ℕ, fd v 24 24 = v / 16777216 % 16777216 := fun v => by
    show (v >>> 24) % 2 ^ 24 = _
    rw [Nat.shiftRight_eq_div_pow]; norm_num
  rw [e0] at h2
  refine ⟨h1, ?_⟩
  show (fd (P.V j) 0 24 = t ∧ fd (P.V j) 24 24 = u) ∨ (fd (P.V j) 0 24 = u ∧ fd (P.V j) 24 24 = t)
  rw [e1, e2]
  have h2' : P.V j % 281474976710656 = t + 16777216 * u ∨ P.V j % 281474976710656 = u + 16777216 * t := h2
  generalize P.V j = v at h2' ⊢
  omega

theorem hv_num (i : ℕ) : P.num.hv i = (fd (P.V i) 48 48 : ℤ) - 140737488355328 := rfl

theorem nxOK_spec (hx : ∀ a < 64, ∀ b < 64, P.nx a b = MNum.spread (MNum.or8 (P.wm a b))) {c0 c1 c2 m0 m1 : ℕ} (h1 : upC c1 m1 < 64)
    (h2 : ∀ m < 8, upC c2 m < 64) : P.fAllowed c1 c2 (upC c0 m0) (upC c1 m1) = P.num.allowed c0 c1 c2 m0 m1 := by
  unfold fAllowed fAllowed1 MNum.allowed
  rw [orB_eq]
  refine List.foldr_ext _ _ _ fun m hm acc => ?_
  rw [List.mem_range] at hm
  have e : rup c2 m = upC c2 m := rfl
  rw [tb_eq, e, hx _ h1 _ (h2 m hm), selN_eq]
  rfl

theorem vt_num (i : ℕ) : P.num.vt i = fd (P.V i) 0 24 := rfl
theorem vb_num (i : ℕ) : P.num.vb i = fd (P.V i) 24 24 := rfl

/-- A silent step of either state. -/
theorem sil_of_fast {k u s q j : ℕ} {h : ℤ} {h0 : ℕ} (hu : u < 16777216) (ha : MNum.allow (kd (P.S k)) s ≠ 0) (hq : slot (kd (P.S k)) s = q)
    (hh : h = (h0 : ℤ) - 140737488355328) (hf : P.fSil1 (en (P.S k) q) u h0 j = true) :
    P.num.At j (P.num.tab k s - 1) u ∧ P.num.hv j + P.num.phi k s ≤ h := by
  subst hq
  unfold fSil1 at hf
  rw [Bool.and_eq_true, Nat.ble_eq] at hf
  obtain ⟨h1, h2⟩ := hf
  rw [P.tab_some ha, P.phi_some ha, Nat.add_sub_cancel, hv_num, hh]
  refine ⟨at_of_fast (tg_lt _) hu h1, ?_⟩
  have h2' : fd (P.V j) 48 48 + ph (P.ent k s) ≤ h0 + 549755813888 := h2
  omega

theorem silOK_of_fast {i : ℕ} (h1 : P.fSil (P.S (P.num.vt i)) (P.num.vb i) (fd (P.V i) 48 48) (P.E (fd (P.V i) 96 40)) (fd (P.V i) 136 16) = true)
    (h2 : P.fSil (P.S (P.num.vb i)) (P.num.vt i) (fd (P.V i) 48 48) (P.E (fd (P.V i) 96 40)) (Nat.add (fd (P.V i) 136 16) 2) = true) :
    P.num.silOK i = true := by
  have ha : P.num.vt i < 16777216 := fd_lt _ _ _
  have hb : P.num.vb i < 16777216 := fd_lt _ _ _
  have hh : P.num.hv i = (fd (P.V i) 48 48 : ℤ) - 140737488355328 := rfl
  have a51 : MNum.allow 2 51 ≠ 0 := by decide
  have a60 : MNum.allow 2 60 ≠ 0 := by decide
  have a48 : MNum.allow 3 48 ≠ 0 := by decide
  unfold MNum.silOK
  rw [Bool.and_eq_true]
  constructor
  · unfold fSil at h1
    rw [selB_eq, selB_eq] at h1
    rw [kind_num]
    by_cases k2 : kd (P.S (P.num.vt i)) = 2
    · rw [ite_eq_right (by rw [k2]; decide), ite_eq_left (Nat.beq_eq.mpr k2), Bool.and_eq_true] at h1
      rw [ite_eq_left k2, Bool.and_eq_true]
      have x := sil_of_fast (s := 51) hb (by rw [k2]; exact a51) (by rw [k2]; rfl) hh h1.1
      have y := sil_of_fast (s := 60) hb (by rw [k2]; exact a60) (by rw [k2]; rfl) hh h1.2
      unfold MNum.silT
      rw [Bool.and_eq_true, Bool.and_eq_true, MNum.isAt_iff, MNum.isAt_iff, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨x, y⟩
    · rw [ite_eq_right k2]
      by_cases k3 : kd (P.S (P.num.vt i)) = 3
      · rw [ite_eq_left (Nat.beq_eq.mpr k3)] at h1
        rw [ite_eq_left k3]
        have x := sil_of_fast (s := 48) hb (by rw [k3]; exact a48) (by rw [k3]; rfl) hh h1
        unfold MNum.silT
        rw [Bool.and_eq_true, MNum.isAt_iff, decide_eq_true_eq]
        exact x
      · rw [ite_eq_right k3]
  · unfold fSil at h2
    rw [selB_eq, selB_eq] at h2
    rw [kind_num]
    by_cases k2 : kd (P.S (P.num.vb i)) = 2
    · rw [ite_eq_right (by rw [k2]; decide), ite_eq_left (Nat.beq_eq.mpr k2), Bool.and_eq_true] at h2
      rw [ite_eq_left k2, Bool.and_eq_true]
      have x := sil_of_fast (s := 51) ha (by rw [k2]; exact a51) (by rw [k2]; rfl) hh h2.1
      have y := sil_of_fast (s := 60) ha (by rw [k2]; exact a60) (by rw [k2]; rfl) hh h2.2
      unfold MNum.silB
      rw [Bool.and_eq_true, Bool.and_eq_true, MNum.isAt_iff, MNum.isAt_iff, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨⟨x.1.symm, x.2⟩, ⟨y.1.symm, y.2⟩⟩
    · rw [ite_eq_right k2]
      by_cases k3 : kd (P.S (P.num.vb i)) = 3
      · rw [ite_eq_left (Nat.beq_eq.mpr k3)] at h2
        rw [ite_eq_left k3]
        have x := sil_of_fast (s := 48) ha (by rw [k3]; exact a48) (by rw [k3]; rfl) hh h2
        unfold MNum.silB
        rw [Bool.and_eq_true, MNum.isAt_iff, decide_eq_true_eq]
        exact ⟨x.1.symm, x.2⟩
      · rw [ite_eq_right k3]

theorem mkOf_up : ∀ c < 64, ∀ m < 8, mkOf c (upC c m) = m := by decide +kernel

theorem fd_shift (x s t w : ℕ) : fd (Nat.shiftRight x s) t w = fd x (s + t) w := by
  show ((x >>> s) >>> t) % 2 ^ w = (x >>> (s + t)) % 2 ^ w
  rw [Nat.shiftRight_add]

/-- What is paid, from the window record. -/
theorem pay_fast (c0 c1 c2 m0 m1 m : ℕ) (h0 : c0 < 64) (h1 : c1 < 64) (h2 : c2 < 64) (g0 : m0 < 8) (g1 : m1 < 8) (g : m < 8) :
    P.num.payN (c0, c1, c2) (upC c0 m0, upC c1 m1, upC c2 m) =
      (fd (Nat.shiftRight (P.B (ix (c0, c1, c2))) (Nat.mul 48 (Nat.add m0 (Nat.mul 8 m1)))) (Nat.mul 3072 m) 48 : ℤ) - 140737488355328 := by
  rw [fd_shift]
  unfold MNum.payN
  simp only [num]
  rw [mkOf_up _ h0 _ g0, mkOf_up _ h1 _ g1, mkOf_up _ h2 _ g]
  have e : pay (P.B (ix (c0, c1, c2))) (m0 + 8 * m1 + 64 * m) = fd (P.B (ix (c0, c1, c2))) (Nat.mul 48 (Nat.add m0 (Nat.mul 8 m1)) + Nat.mul 3072 m) 48 := by
    unfold pay
    congr 1
    show 48 * (m0 + 8 * m1 + 64 * m) = 48 * (m0 + 8 * m1) + 3072 * m
    ring
  rw [e]
  ring

theorem edge_of_fast {i x j R c0 c1 c2 m0 m1 : ℕ} (hx : x < 512)
    (ha : MNum.allow (kd (P.S (P.num.vt i))) (MNum.topL (x % 64) (x / 64)) ≠ 0 ∧ MNum.allow (kd (P.S (P.num.vt i))) (MNum.topL (x % 64) (x / 64)) < 64)
    (hb : MNum.allow (kd (P.S (P.num.vb i))) (MNum.botL (x % 64) (x / 64)) ≠ 0 ∧ MNum.allow (kd (P.S (P.num.vb i))) (MNum.botL (x % 64) (x / 64)) < 64)
    (hs : ∀ κ g, MNum.allow κ g ≠ 0 ∧ MNum.allow κ g < 64 → slot κ g = g)
    (hp : ∀ m < 8, P.num.payAtN i m = (fd (Nat.shiftRight (P.B (ix (c0, c1, c2))) (Nat.mul 48 (Nat.add m0 (Nat.mul 8 m1)))) (Nat.mul 3072 m) 48 : ℤ) - 140737488355328)
    (hR : R = fd (P.V i) 48 48 + (141836999983104 + P.eta))
    (h : P.fEdge (P.S (P.num.vt i)) (P.S (P.num.vb i)) (Nat.shiftRight (P.B (ix (c0, c1, c2))) (Nat.mul 48 (Nat.add m0 (Nat.mul 8 m1)))) R x j = true) :
    P.num.edgeOK i (x, j) = true := by
  unfold fEdge fEdge1 at h
  rw [offT_eq _ hx, offB_eq _ hx] at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  have ea : Nat.shiftRight (P.S (P.num.vt i)) (Nat.add 64 (Nat.mul 64 (MNum.topL (x % 64) (x / 64)))) =
      P.ent (P.num.vt i) (MNum.topL (x % 64) (x / 64)) := by unfold ent; rw [hs _ _ ha]; rfl
  have eb : Nat.shiftRight (P.S (P.num.vb i)) (Nat.add 64 (Nat.mul 64 (MNum.botL (x % 64) (x / 64)))) =
      P.ent (P.num.vb i) (MNum.botL (x % 64) (x / 64)) := by unfold ent; rw [hs _ _ hb]; rfl
  rw [ea, eb] at h1 h2
  unfold MNum.edgeOK
  rw [Bool.and_eq_true, MNum.isAt_iff, decide_eq_true_eq]
  dsimp only
  rw [P.tab_some ha.1, P.tab_some hb.1, P.phi_some ha.1, P.phi_some hb.1, Nat.add_sub_cancel, Nat.add_sub_cancel, hv_num, hv_num, hp _ (by omega)]
  refine ⟨at_of_fast (tg_lt _) (tg_lt _) h1, ?_⟩
  have h2' : fd (Nat.shiftRight (P.B (ix (c0, c1, c2))) (Nat.mul 48 (Nat.add m0 (Nat.mul 8 m1)))) (Nat.mul 3072 (x / 64)) 48 + fd (P.V (j)) 48 48 +
      ph (P.ent (P.num.vt i) (MNum.topL (x % 64) (x / 64))) + ph (P.ent (P.num.vb i) (MNum.botL (x % 64) (x / 64))) ≤ R := h2
  have he : P.num.eta = (P.eta : ℤ) := rfl
  rw [he]
  omega

theorem jc_lt (e e' : ℕ) : MNum.jc e e' < 64 := by rw [MNum.jc_eq]; exact joinC_lt _ _
theorem jm_lt (e e' : ℕ) : MNum.jm e e' < 8 := by rw [MNum.jm_eq]; exact joinM_lt _ _

theorem slot_read : ∀ κ g, MNum.allow κ g ≠ 0 ∧ MNum.allow κ g < 64 → slot κ g = g := by
  intro κ g ⟨h0, h1⟩
  unfold slot
  by_cases k2 : κ = 2
  · subst k2
    exfalso
    revert h0 h1
    show (if g = 51 then 66 else if g = 60 then 72 else 0) ≠ 0 → (if g = 51 then 66 else if g = 60 then 72 else 0) < 64 → False
    split_ifs <;> omega
  · rw [ite_eq_right k2, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    revert h1
    decide

theorem mem_reads {L : ℕ → ℕ → ℕ} {κ x : ℕ} (h : (MNum.reads L κ).testBit x = true) :
    x < 512 ∧ MNum.allow κ (L (x % 64) (x / 64)) ≠ 0 ∧ MNum.allow κ (L (x % 64) (x / 64)) < 64 := by
  unfold MNum.reads at h
  rw [testBit_lmask, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact h

/-- **The fast test of a vertex.** -/
theorem vertex_of_fast (hx : ∀ a < 64, ∀ b < 64, P.nx a b = MNum.spread (MNum.or8 (P.wm a b))) (hst : ∀ k < P.K, P.fSt k = true) {i : ℕ}
    (h : P.fVert i = true) : P.num.vertexOK i = true := by
  unfold fVert fVert1 fVert2 at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨horder, hs, hread⟩ := h
  rw [Bool.and_eq_true] at hs
  obtain ⟨hs1, hs2⟩ := hs
  unfold fOrd at horder
  have hb : P.num.vb i < P.K := by
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq] at horder; exact horder.1.2
  have ha : P.num.vt i < P.K := by
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at horder; exact lt_of_le_of_lt horder.1.1 hb
  have kind6 : ∀ k < P.K, kd (P.S k) < 6 := fun k hk => (MNum.state_spec (P.state_of_fast (hst k hk))).2.2.2.2.1
  unfold MNum.vertexOK
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨horder, silOK_of_fast hs1 hs2⟩, ?_⟩
  unfold fRead fRead1 at hread
  rw [Bool.and_eq_true, Nat.beq_eq, allB_iff] at hread
  obtain ⟨hmask, hall⟩ := hread
  have e0 : P.num.colAt i 0 = rjc (Nat.mod (Nat.div (la (P.S (P.num.vt i))) 4096) 64) (Nat.mod (Nat.div (la (P.S (P.num.vb i))) 4096) 64) := rfl
  have e1 : P.num.colAt i 1 = rjc (Nat.mod (Nat.div (la (P.S (P.num.vt i))) 64) 64) (Nat.mod (Nat.div (la (P.S (P.num.vb i))) 64) 64) := rfl
  have e2 : P.num.colAt i 2 = rjc (Nat.mod (la (P.S (P.num.vt i))) 64) (Nat.mod (la (P.S (P.num.vb i))) 64) := by
    show MNum.jc (la (P.S (P.num.vt i)) / 1 % 64) (la (P.S (P.num.vb i)) / 1 % 64) = _
    rw [Nat.div_one, Nat.div_one]; rfl
  have f1 : P.num.markAt i 1 = rjm (Nat.mod (Nat.div (la (P.S (P.num.vt i))) 64) 64) (Nat.mod (Nat.div (la (P.S (P.num.vb i))) 64) 64) := rfl
  have f2 : P.num.markAt i 2 = rjm (Nat.mod (la (P.S (P.num.vt i))) 64) (Nat.mod (la (P.S (P.num.vb i))) 64) := by
    show MNum.jm (la (P.S (P.num.vt i)) / 1 % 64) (la (P.S (P.num.vb i)) / 1 % 64) = _
    rw [Nat.div_one, Nat.div_one]; rfl
  have hall' : ∀ t < fd (P.V i) 136 16, P.fEdge (P.S (P.num.vt i)) (P.S (P.num.vb i))
      (Nat.shiftRight (P.B (ix (P.num.colAt i 0, P.num.colAt i 1, P.num.colAt i 2))) (Nat.mul 48 (Nat.add (P.num.markAt i 1) (Nat.mul 8 (P.num.markAt i 2)))))
      (Nat.add (fd (P.V i) 48 48) (Nat.add 141836999983104 P.eta)) (ex (P.E (fd (P.V i) 96 40)) t) (ej (P.E (fd (P.V i) 96 40)) t) = true := by
    rw [e0, e1, e2, f1, f2]; exact hall
  have hmask' : Nat.land (Nat.land (P.fAllowed (P.num.colAt i 1) (P.num.colAt i 2) (upC (P.num.colAt i 0) (P.num.markAt i 1)) (upC (P.num.colAt i 1) (P.num.markAt i 2)))
      (rdT (kd (P.S (P.num.vt i))))) (rdB (kd (P.S (P.num.vb i)))) = lmask ((P.num.succ i).map Prod.fst) := by
    rw [e0, e1, e2, f1, f2]
    refine Eq.trans hmask ?_
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Bool.eq_iff_iff, testBit_orB, testBit_lmask]
    show (∃ k < _, Nat.testBit (2 ^ _) x = true) ↔ x ∈ ((List.range (fd (P.V i) 136 16)).map fun t => (ex (P.E (fd (P.V i) 96 40)) t, ej (P.E (fd (P.V i) 96 40)) t)).map Prod.fst
    simp only [Nat.testBit_two_pow, decide_eq_true_eq, List.mem_map, List.mem_range, exists_exists_and_eq_and]
  have c0 : P.num.colAt i 0 < 64 := jc_lt _ _
  have c1 : P.num.colAt i 1 < 64 := jc_lt _ _
  have c2 : P.num.colAt i 2 < 64 := jc_lt _ _
  have m1 : P.num.markAt i 1 < 8 := jm_lt _ _
  have m2 : P.num.markAt i 2 < 8 := jm_lt _ _
  have hup : ∀ c < 64, ∀ m < 8, upC c m < 64 := by decide +kernel
  rw [nxOK_spec hx (hup _ c1 _ m2) (hup _ c2), rdT_eq _ (kind6 _ ha), rdB_eq _ (kind6 _ hb)] at hmask'
  unfold MNum.readOK
  rw [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true]
  refine ⟨hmask', fun e he => ?_⟩
  have hbit := (testBit_lmask _ _).mpr (List.mem_map_of_mem (f := Prod.fst) he)
  rw [← hmask'] at hbit
  change Nat.testBit ((P.num.allowed _ _ _ _ _ &&& MNum.reads MNum.topL _) &&& MNum.reads MNum.botL _) _ = true at hbit
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hbit
  have r1 := mem_reads hbit.1.2
  have r2 := mem_reads hbit.2
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
  exact edge_of_fast r1.1 r1.2 r2.2 slot_read (fun m hm => pay_fast _ _ _ _ _ _ c0 c1 c2 m1 m2 hm) rfl (hall' t (List.mem_range.mp ht))

end MPack

end StripRegular
