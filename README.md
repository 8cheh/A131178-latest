# A131178：Gladkovskii 连分数猜想的证明

## 最初来源

这个问题的最初公开来源是 OEIS 条目 [A131178](https://oeis.org/A131178)。

序列本身由 Wenjin Woan 于 2007 年 10 月 31 日提交。条目名称是：Non-plane increasing unary binary (0-1-2) trees where the nodes of outdegree 1 come in 2 colors。它计数非平面递增一元-二元树，其中出度为 1 的结点有两种颜色。当前偏置从 $`n=1`$ 起，前几项是

```math
1,2,5,16,64,308,1730,11104,80176,643232,\ldots
```

本仓库所证明的猜想，是 Sergei N. Gladkovskii 于 2013 年 11 月 19 日写在同一条目公式栏中的一行。原文是

> G.f.: conjecture: $`T(0)/(1-2x)-1`$, where

```math
T(k)=1-\frac{x^2(k+1)(k+2)}{x^2(k+1)(k+2)-2\bigl(1-2x(k+1)\bigr)\bigl(1-2x(k+2)\bigr)/Q(k+1)}.
```

同一条目里，Gladkovskii 还在 2013 年 9 月 24 日和 10 月 2 日写下了两条生成函数连分数，形式都是 $`1/Q(0)`$，并且没有标成猜想。2013 年 11 月 30 日的指数型生成函数连分数是另一条公式。下面证明的是 11 月 19 日这一条。

2016 年 11 月 23 日，Michael Somos 把条目偏置从 0 改成 1，使之与名称和例子一致。猜想原文写于改偏置之前。

Peter Bala 于 2011 年 9 月 1 日在同一条目中记录了指数型生成函数所满足的微分方程。证明从这条方程出发。

## 所证明的命题

本仓库证明的是 2013 年 11 月 19 日那条猜想的修正形式。10 月 2 日的 $`1/Q(0)`$ 公式在证明中作为中间步骤出现，它本身不是这里要解决的猜想。

令 $`a(0)=0`$，并令 $`a(n)`$ 在 $`n\ge 1`$ 时等于 A131178 的第 $`n`$ 项。令

```math
d_j=1-2jx,\qquad \alpha_k=(k+1)(k+2)x^2,
```

并由修正后的递推

```math
T(k)=1-\frac{\alpha_k}{\alpha_k-2d_{k+1}d_{k+2}/T(k+1)}
```

定义形式幂级数 $`T(k)`$。所证明的命题是：对每一个整数 $`n\ge 0`$，

```math
[x^n]\frac{T(0)}{1-2x}=a(n+1).
```

按当前 OEIS 偏置，这等价于普通生成函数

```math
\sum_{n\ge 1}a(n)x^n=\frac{x\,T(0)}{1-2x}.
```

原文与这个命题有三处差别：递推分母写的是 $`Q(k+1)`$，生成函数末尾减了 1，并且 2016 年改偏置之后，条目中的普通生成函数从 $`x`$ 开始。下面的证明针对上面写出的修正命题。按原文把 $`Q`$ 代入后，级数从 $`x^3`$ 起就与序列不符。

## Lean 形式化

同一命题已经在 Lean 4 中形式化，工具链版本是 `leanprover/lean4:v4.37.1`。主定理位于 [`A131178/Main.lean`](A131178/Main.lean)：

- `gladkovskii_oeis`：对每个 $`n`$，$`[x^n]\,T(0)/(1-2x)=a(n+1)`$。
- `gladkovskii_conjecture`：对每个 $`n`$，当前偏置下普通生成函数的 $`x^n`$ 系数等于 $`a(n)`$。

其中 $`T`$ 由修正后的猜想递推定义，在形式化中记为 `oeisT`。序列由上述微分方程的系数递推定义，记为 `a`。形式化只使用 Lean 核心库中的有理数，不依赖 Mathlib。在仓库根目录执行 `lake build`，内核接受全部文件后，即确认这两个定理对所有自然数成立。

## 记号与所证命题

令 $`a(0)=0`$，并令 $`a(n)`$ 在 $`n\ge 1`$ 时等于当前偏置下 A131178 的第 $`n`$ 项。指数型生成函数

```math
A(x)=\sum_{n\ge 0}a(n)\frac{x^n}{n!}
```

满足 $`A(0)=0`$ 和

```math
A'=1+2A+\frac12 A^2.
```

等价地，$`a(1)=1`$，并且对 $`n\ge 1`$，

```math
a(n+1)=2a(n)+\frac12\sum_{k=0}^{n}\binom{n}{k}a(k)a(n-k).
```

记旧偏置下的普通生成函数为

```math
G(x)=\sum_{n\ge 0}a(n+1)x^n=1+2x+5x^2+16x^3+\cdots.
```

当前偏置下的普通生成函数是 $`xG(x)`$。

原文把递推分母中的下一层写成了 $`Q(k+1)`$，并在生成函数末尾减去 1。同一页上

```math
Q(k)=1-2x(k+1)-\frac12 x^2(k+1)(k+2)/Q(k+1)
```

给出的 $`1/Q(0)`$ 等于 $`G(x)`$。把这个 $`Q`$ 代入原文的 $`T`$ 递推后，$`T(0)/(1-2x)`$ 的系数从 $`x^3`$ 起成为 $`1,2,5,12,\ldots`$，与 $`G(x)`$ 不符。再减去 1 之后，常数项也不再相符。与序列一致的读法，是把 $`Q(k+1)`$ 换成同一连分数的下一层 $`T(k+1)`$。

下面证明的命题是：令

```math
d_j=1-2jx,\qquad \alpha_k=(k+1)(k+2)x^2,
```

并由

```math
T(k)=1-\frac{\alpha_k}{\alpha_k-2d_{k+1}d_{k+2}/T(k+1)}
```

定义形式幂级数 $`T(k)`$，则

```math
G(x)=\frac{T(0)}{1-2x}.
```

因此，当前偏置下的普通生成函数等于 $`xT(0)/(1-2x)`$。原文末尾的 $`-1`$ 对两种偏置都不给出相应的生成函数。

## 证明

### 1. 微分方程的两个推论

令 $`\psi=A'`$。由 $`A(0)=0`$ 和微分方程得 $`\psi(0)=1`$。对微分方程求导，

```math
\psi'=2\psi+A\psi=\psi(2+A).
```

又因为 $`\psi=1+2A+\frac12 A^2`$，两边乘以 $`\psi`$ 得到

```math
\psi^2=\psi+2A\psi+\frac12 A^2\psi.
```

### 2. 微分阶梯

对 $`k\ge 0`$ 定义

```math
\varphi_k=\frac{\psi A^k}{k!}.
```

于是 $`\varphi_0=\psi`$，并且

```math
\varphi_0'=2\varphi_0+\varphi_1.
```

对 $`k\ge 1`$，

```math
\varphi_k'=\varphi_{k-1}+2(k+1)\varphi_k+\lambda_{k+1}\varphi_{k+1},
```

其中 $`\lambda_m=m(m+1)/2`$。

$`k=0`$ 的情形就是 $`\psi'=\psi(2+A)`$。对 $`k=m+1`$，先求导：

```math
\bigl(\psi A^{m+1}\bigr)'=\psi(2+A)A^{m+1}+(m+1)\psi^2 A^m.
```

把 $`\psi^2=\psi+2A\psi+\frac12 A^2\psi`$ 代入第二项，

```math
(m+1)\psi^2 A^m=(m+1)\psi A^m+2(m+1)\psi A^{m+1}+\frac{m+1}{2}\psi A^{m+2}.
```

合并同类项，

```math
\bigl(\psi A^{m+1}\bigr)'=(m+1)\psi A^m+2(m+2)\psi A^{m+1}+\frac{m+3}{2}\psi A^{m+2}.
```

两边除以 $`(m+1)!`$，并用

```math
\frac{m+3}{2(m+1)!}=\lambda_{m+2}\frac{1}{(m+2)!},
```

即得所写的阶梯。

### 3. Stieltjes 表

令

```math
H_{k,n}=n!\,[x^n]\varphi_k.
```

因为 $`A(0)=0`$ 且 $`\psi(0)=1`$，级数 $`\varphi_k`$ 从 $`x^k`$ 开始，并且 $`H_{k,k}=1`$。当 $`n<k`$ 时 $`H_{k,n}=0`$。又 $`\varphi_0=A'`$，所以

```math
H_{0,n}=a(n+1).
```

比较阶梯两边 $`x^n`$ 的系数，再乘以 $`n!`$，得到

```math
H_{0,n+1}=2H_{0,n}+\lambda_1 H_{1,n},
```

以及对 $`k\ge 1`$，

```math
H_{k,n+1}=H_{k-1,n}+2(k+1)H_{k,n}+\lambda_{k+1}H_{k+1,n}.
```

这里 $`\lambda_1=1`$。

### 4. 行生成函数

令

```math
S_k(x)=\sum_{n\ge 0}H_{k,n}x^n.
```

上面的递推等价于

```math
S_0=1+2xS_0+\lambda_1 x S_1,
```

```math
S_{k+1}=xS_k+2(k+2)xS_{k+1}+\lambda_{k+2}xS_{k+2}.
```

由消失性质和 $`H_{k,k}=1`$，可以写成 $`S_k=x^k U_k`$，其中 $`U_k(0)=1`$。代入后得到

```math
U_0=1+2xU_0+\lambda_1 x^2 U_1,
```

```math
U_{k+1}=U_k+2(k+2)xU_{k+1}+\lambda_{k+2}x^2 U_{k+2}.
```

### 5. Jacobi 连分数

令 $`J_0=U_0`$，并对 $`k\ge 1`$ 令 $`J_k=U_k/U_{k-1}`$。每个 $`J_k`$ 的常数项都是 1。

把 $`U_0`$ 的方程除以 $`U_0`$，得到

```math
J_0=\frac{1}{1-2x-\lambda_1 x^2 J_1}.
```

把 $`U_{k+1}`$ 的方程除以 $`U_k`$，得到 $`J_{k+1}=1+2(k+2)x J_{k+1}+\lambda_{k+2}x^2 J_{k+1}J_{k+2}`$，也就是

```math
J_{k+1}=\frac{1}{1-2(k+2)x-\lambda_{k+2}x^2 J_{k+2}}.
```

把下标改写一遍，对每个 $`k\ge 0`$ 都有

```math
J_k=\frac{1}{1-2(k+1)x-\lambda_{k+1}x^2 J_{k+1}}.
```

同时 $`J_0=U_0=S_0`$，所以

```math
J_0(x)=\sum_{n\ge 0}H_{0,n}x^n=\sum_{n\ge 0}a(n+1)x^n=G(x).
```

### 6. 等价的 $`T`$ 递推

令 $`T(k)=d_{k+1}J_k`$。因为 $`d_{k+1}(0)=1`$ 且 $`J_k(0)=1`$，所以 $`T(k)(0)=1`$。Jacobi 方程可以写成

```math
J_k\bigl(d_{k+1}-\lambda_{k+1}x^2 J_{k+1}\bigr)=1.
```

由 $`J_{k+1}=T(k+1)/d_{k+2}`$，

```math
\lambda_{k+1}x^2 J_{k+1}=\frac{\lambda_{k+1}x^2}{d_{k+2}}T(k+1).
```

因此

```math
d_{k+1}-\lambda_{k+1}x^2 J_{k+1}=d_{k+1}\bigl(1-\rho_k T(k+1)\bigr),
```

其中

```math
\rho_k=\frac{\lambda_{k+1}x^2}{d_{k+1}d_{k+2}}.
```

代回 Jacobi 方程，并用 $`T(k)=d_{k+1}J_k`$，得到

```math
T(k)\bigl(1-\rho_k T(k+1)\bigr)=1,
```

即

```math
T(k)=\frac{1}{1-\rho_k T(k+1)}.
```

又 $`d_1=1-2x`$，所以

```math
J_0=\frac{T(0)}{1-2x}.
```

结合第 5 步，

```math
G(x)=\frac{T(0)}{1-2x}.
```

### 7. 与更正后的猜想公式相同

因为 $`2\lambda_{k+1}=(k+1)(k+2)`$，所以 $`\alpha_k=2\lambda_{k+1}x^2`$，从而

```math
\rho_k=\frac{\alpha_k}{2d_{k+1}d_{k+2}}.
```

更正后的单步公式是

```math
T(k)=1-\frac{\alpha_k}{\alpha_k-2d_{k+1}d_{k+2}/T(k+1)}.
```

记 $`N=2d_{k+1}d_{k+2}/T(k+1)`$。分母是 $`\alpha_k-N=-(N-\alpha_k)`$，于是

```math
1-\frac{\alpha_k}{\alpha_k-N}=1+\frac{\alpha_k}{N-\alpha_k}=\frac{N}{N-\alpha_k}.
```

另一方面，

```math
\rho_k T(k+1)=\frac{\alpha_k}{N},
```

所以

```math
1-\rho_k T(k+1)=\frac{N-\alpha_k}{N},
```

从而

```math
\frac{1}{1-\rho_k T(k+1)}=\frac{N}{N-\alpha_k}.
```

两条递推给出同一个形式幂级数。因此，由更正后的猜想公式定义的连分数满足

```math
\sum_{n\ge 0}a(n+1)x^n=\frac{T(0)}{1-2x}.
```

当前偏置下 $`a(0)=0`$，普通生成函数等于 $`xT(0)/(1-2x)`$。

以上各步都在形式幂级数环中进行。常数项非零的级数可逆；$`\rho_k`$ 的常数项和一次项都是 0，所以 $`T(k)`$ 的每个系数只依赖下一层已经确定的较低次系数，递推对所有次数都有定义。

## 意义与所用工具

这条 November 公式在 OEIS 上仍标为 conjecture。修正之后，它给出 A131178 普通生成函数的一个连分数表达式，并且这个表达式与 October 的 Jacobi 连分数等价。原文不能按字面成立，需要把下一层改成 $`T(k+1)`$，并去掉末尾的 $`-1`$。Lean 检查的是对所有次数都成立的系数恒等式。

证明使用的数学工具是：指数型生成函数及其 Riccati 微分方程，形式幂级数的求导与求逆，微分阶梯和 Stieltjes 表，Jacobi 连分数，以及从 $`J`$ 分数到 $`T`$ 分数的等价变换。机器检查使用 Lean 4 内核。

## Lean 文件

- [`A131178/Sequence.lean`](A131178/Sequence.lean)：序列及其递推。
- [`A131178/EGF.lean`](A131178/EGF.lean)：指数型生成函数与微分方程。
- [`A131178/Ladder.lean`](A131178/Ladder.lean)：微分阶梯与 Stieltjes 表。
- [`A131178/Fraction.lean`](A131178/Fraction.lean)：Jacobi 连分数，并证明它生成 $`\sum a(n+1)x^n`$。
- [`A131178/Main.lean`](A131178/Main.lean)：$`T`$ 递推、修正后的猜想公式，以及主定理。
