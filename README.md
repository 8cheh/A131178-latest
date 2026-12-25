# A131178：Gladkovskii 连分数猜想的 Lean 证明

本仓库给出 OEIS [A131178](https://oeis.org/A131178) 上 Sergei N. Gladkovskii 于 2013-11-19 提出的连分数猜想的完整证明，并用 Lean 4 内核逐步检查。主定理对所有 `n` 成立，不是只核对前几项。

## 最初来源

这个问题的最初公开来源是 OEIS 条目 [A131178](https://oeis.org/A131178)。

- 序列本身由 Wenjin Woan 于 2007-10-31 提交到 OEIS。条目名称是：Non-plane increasing unary binary (0-1-2) trees where the nodes of outdegree 1 come in 2 colors.
- 本仓库所证明的猜想，是 Sergei N. Gladkovskii 于 2013-11-19 写在同一条目 FORMULA 栏中的一行，原文署名是 `Sergei N. Gladkovskii, Nov 19 2013`。原文如下：

```
G.f.: conjecture: T(0)/(1-2*x) -1,
where T(k) = 1 - x^2*(k+1)*(k+2)
  / (x^2*(k+1)*(k+2) - 2*(1-2*x*(k+1))*(1-2*x*(k+2))/Q(k+1) );
(continued fraction).
```

同一条目里还有 Gladkovskii 更早写下的两条连分数，日期分别是 2013-09-24 和 2013-10-02。那两条给出的是 `1/Q(0)`，在 OEIS 上没有标成 conjecture。2013-11-30 的指数型生成函数连分数是另一条公式。本仓库处理的是 2013-11-19 这一条猜想。

2016-11-23，Michael Somos 把该条目的偏置从 0 改成 1，使之与名称和例子一致。猜想原文是在改偏置之前写下的。

序列从 `n = 1` 起为

```
1, 2, 5, 16, 64, 308, 1730, 11104, 80176, 643232, ...
```

它计数非平面递增一元-二元树，其中出度为 1 的结点有两种颜色。指数型生成函数 `A` 满足 `A(0) = 0` 和

```
A' = 1 + 2A + A²/2.
```

Lean 中的 `a` 采用这个微分方程给出的系数递推，并令 `a(0) = 0`。于是当前 OEIS 偏置下的 `a(n)` 就是这里的 `a n`。

## 猜想原文与必须做的更正

OEIS 当前条目写的是：

```
G.f.: conjecture: T(0)/(1-2*x)-1,
where T(k) = 1 - x^2*(k+1)*(k+2)
  / (x^2*(k+1)*(k+2) - 2*(1-2*x*(k+1))*(1-2*x*(k+2))/Q(k+1)).
```

同一页更早的一条公式定义了

```
Q(k) = 1 - 2*x*(k+1) - (1/2)*x^2*(k+1)*(k+2)/Q(k+1),
```

并且普通生成函数是 `1/Q(0)`。把猜想里的 `Q(k+1)` 按这个 `Q` 代入，得到的 `T(0)/(1-2x)` 从 `x³` 起就与旧偏置生成函数不符：系数是 `1, 2, 5, 12, ...`，而旧偏置生成函数是 `1, 2, 5, 16, ...`。原文还要再减 1，常数项也会一起偏掉。

与序列一致的读法是把分母中的 `Q(k+1)` 改成同一个连分数的下一层 `T(k+1)`。更正后，

```
T(k) = 1 - α_k / (α_k - 2 d_{k+1} d_{k+2} / T(k+1)),
α_k = (k+1)(k+2) x²,
d_j = 1 - 2 j x,
```

并且

```
∑_{n≥0} a(n+1) x^n = T(0)/(1-2x).
```

这正是 2016 年把偏置从 0 改到 1 之前的普通生成函数 `1 + 2x + 5x² + ...`。当前偏置下的普通生成函数是 `x + 2x² + 5x³ + ...`，因此等于 `x T(0)/(1-2x)`。

原文末尾的 `-1` 对两种偏置都不成立：

- 若按旧偏置，`T(0)/(1-2x)` 已经是 `1 + 2x + 5x² + ...`，再减 1 会丢掉常数项。
- 若按当前偏置，`T(0)/(1-2x) - 1 = 2x + 5x² + ...`，与 `x + 2x² + 5x³ + ...` 不同。

Lean 中的 `oeisExpr` 就是上面更正后的单步公式，`oeisT` 是由该公式按次数递归得到的连分数。

## 证明概要

1. 由 `A' = 1 + 2A + A²/2` 得到 `ψ = A'` 满足 `ψ' = ψ(2+A)`，以及 `ψ²` 的 Riccati 关系。
2. 令 `φ_k = ψ A^k / k!`。这些函数满足微分阶梯，从而 Stieltjes 表 `H_{k,n} = n! [z^n] φ_k` 满足三项递推。
3. 该递推给出 Jacobi 连分数 `J_k = 1 / (1 - 2(k+1)x - λ_{k+1} x² J_{k+1})`，其中 `λ_m = m(m+1)/2`，并且 `J_0 = ∑ a(n+1) x^n`。
4. 令 `T(k) = d_{k+1} J_k`。J 分数的分母可以提出因子 `d_{k+1}`，于是 `T` 满足 `T(k) = 1 / (1 - ρ_k T(k+1))`，且 `J_0 = T(0)/(1-2x)`。
5. 代数变形表明，更正后的 OEIS 单步公式与 `1 / (1 - ρ_k T(k+1))` 是同一个形式幂级数。因此 `oeisT` 就是这个 `T`，主定理成立。

形式幂级数在 `Rat` 上实现，不依赖 Mathlib。级数相等按系数逐项证明。连分数按次数递归定义：第 `n+1` 次系数只依赖下一层已经确定的较低次系数。

## 主定理

旧偏置，也就是更正后的生成函数恒等式：

```lean
theorem gladkovskii_oeis (n : Nat) :
    mul (oeisT 0) (invCoeff (dLin 1)) n = a (n + 1)
```

当前 OEIS 偏置：

```lean
theorem gladkovskii_conjecture (n : Nat) :
    (if n = 0 then (0 : Rat)
     else mul (oeisT 0) (invCoeff (dLin 1)) (n - 1)) = a n
```

`dLin 1` 是 `1 - 2x`，`invCoeff` 是常数项非零时的形式逆。这两个定理对每一个自然数 `n` 成立。

`#print axioms` 显示它们只依赖 Lean 的标准公理 `propext`、`Classical.choice` 和 `Quot.sound`。证明中没有 `sorry`，也没有 `native_decide`。

## 重建检查

需要 [elan](https://github.com/leanprover/elan)。工具链版本写在 `lean-toolchain` 中。

```bash
lake build
```

成功结束即表示内核接受了包括 `gladkovskii_conjecture` 在内的全部证明。

查看主定理所依赖的公理时，把下面两行存成临时文件，再执行 `lake env lean`：

```lean
import A131178.Main
#print axioms A131178.gladkovskii_conjecture
```
